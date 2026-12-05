// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package spec

import (
	"errors"
	"fmt"
	"slices"
)

type token struct{ version, slot uint8 }
type cell struct{ state, payload uint8 }
type writer struct {
	pc, scan, observed, hazards, left uint8
	base, hazard, published           token
}
type reader struct {
	pc           uint8
	seen, hazard token
}
type machine struct {
	root    token
	cells   [3]cell
	writers [2]writer
	reader  reader
}

const private uint8 = 255

var errStateLimit = errors.New("publication exploration state limit")

// Exploration counts the distinct states admitted to the search and the enabled
// transitions examined.
// Counterexample lists the initial state, each actor and its resulting state,
// and the invariant that failed.
type Exploration struct {
	States, Transitions int
	Counterexample      []string
}

func (m machine) check() string {
	if m.cells[m.root.slot].payload != m.root.version {
		return "root payload changed"
	}
	for i, w := range m.writers {
		if w.pc >= 3 && w.pc <= 11 && m.cells[w.base.slot].payload != w.base.version {
			return fmt.Sprintf("writer %d lost its protected base", i)
		}
		if w.pc >= 7 && w.pc <= 8 && m.cells[w.scan].state != private {
			return fmt.Sprintf("writer %d lost its private reservation", i)
		}
	}
	if m.reader.pc >= 3 && m.reader.pc <= 4 && m.cells[m.reader.seen.slot].payload != m.reader.seen.version {
		return "reader observed recycled payload"
	}
	for _, c := range m.cells {
		if c.state != 0 && c.state != private && c.state != c.payload {
			return "committed tag mismatches payload"
		}
	}
	return ""
}

func (m machine) step(actor int, unsafeFinalize bool) (machine, bool) {
	if actor == 2 {
		r := &m.reader
		switch r.pc {
		case 0:
			r.seen = m.root
			r.pc = 1
		case 1:
			r.hazard = r.seen
			r.pc = 2
		case 2:
			if r.seen == m.root {
				r.pc = 3
			} else {
				r.pc = 0
			}
		case 3:
			if m.cells[r.seen.slot].state == private {
				m.cells[r.seen.slot].state = r.seen.version
			}
			r.pc = 4
		case 4:
			r.hazard = token{}
			r.pc = 5
		default:
			return m, false
		}
		return m, true
	}
	w := &m.writers[actor]
	switch w.pc {
	case 0:
		w.base = m.root
		w.pc = 1
	case 1:
		w.hazard = w.base
		w.pc = 2
	case 2:
		if w.base == m.root {
			w.pc = 3
		} else {
			w.pc = 0
		}
	case 3:
		if m.cells[w.base.slot].state == private {
			m.cells[w.base.slot].state = w.base.version
		}
		w.scan = 0
		w.pc = 4
	case 4:
		if w.scan == uint8(len(m.cells)) {
			w.pc = 11
			w.left = 1
			break
		}
		w.observed = m.cells[w.scan].state
		if w.observed == private || w.observed >= w.base.version {
			w.scan++
			break
		}
		w.hazards = 0
		if w.observed == 0 {
			w.pc = 6
		} else {
			w.pc = 5
		}
	case 5:
		var hazard token
		if w.hazards < 2 {
			hazard = m.writers[w.hazards].hazard
		} else {
			hazard = m.reader.hazard
		}
		if hazard == (token{w.observed, w.scan}) {
			w.scan++
			w.pc = 4
			break
		}
		w.hazards++
		if w.hazards == 3 {
			w.pc = 6
		}
	case 6:
		if m.cells[w.scan].state == w.observed {
			m.cells[w.scan].state = private
			w.pc = 7
		} else {
			w.scan++
			w.pc = 4
		}
	case 7:
		m.cells[w.scan].payload = w.base.version + 1
		w.pc = 8
	case 8:
		if m.root == w.base {
			w.published = token{w.base.version + 1, w.scan}
			m.root = w.published
			if unsafeFinalize {
				w.pc = 9
			} else {
				w.pc = 11
			}
		} else {
			w.pc = 10
		}
	case 9:
		if m.cells[w.published.slot].state == private {
			m.cells[w.published.slot].state = w.published.version
		}
		w.pc = 11
	case 10:
		m.cells[w.scan].state = 0
		w.pc = 0
	case 11:
		w.hazard = token{}
		w.left--
		if w.left == 0 {
			w.pc = 12
		} else {
			w.pc = 0
		}
	default:
		return m, false
	}
	return m, true
}

// ExplorePublication checks the possible schedules for three reusable frames,
// two writers making one and two calls respectively, and one snapshot reader.
// With unsafeFinalize, a writer can touch the frame it published after losing
// protection. The explorer reports a schedule that exposes the error.
// The state limit includes the initial state and any counterexample state.
// If a new state would exceed the limit, the report counts the transition to it.
func ExplorePublication(limit int, unsafeFinalize bool) (Exploration, error) {
	if limit < 1 {
		return Exploration{}, errStateLimit
	}
	initial := machine{root: token{1, 0}, cells: [3]cell{{1, 1}}, writers: [2]writer{{left: 1}, {left: 2}}}
	type node struct {
		state         machine
		parent, actor int
	}
	queue := []node{{state: initial, parent: -1}}
	seen := map[machine]bool{initial: true}
	report := Exploration{States: 1}
	for index := 0; index < len(queue); index++ {
		for actor := range 3 {
			next, active := queue[index].state.step(actor, unsafeFinalize)
			if !active {
				continue
			}
			report.Transitions++
			if seen[next] {
				continue
			}
			if report.States == limit {
				return report, errStateLimit
			}
			seen[next] = true
			queue = append(queue, node{next, index, actor})
			report.States++
			if violation := next.check(); violation != "" {
				report.Counterexample = append(report.Counterexample, violation)
				for at := len(queue) - 1; at >= 0; at = queue[at].parent {
					n := queue[at]
					label := "initial"
					if n.parent >= 0 {
						label = fmt.Sprintf("actor=%d", n.actor)
					}
					report.Counterexample = append(report.Counterexample, fmt.Sprintf("%s root=%+v cells=%+v writers=%+v reader=%+v", label, n.state.root, n.state.cells, n.state.writers, n.state.reader))
				}
				slices.Reverse(report.Counterexample)
				return report, nil
			}
		}
	}
	return report, nil
}
