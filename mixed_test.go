// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package locus_test

import (
	"cmp"
	"fmt"
	"math/rand/v2"
	"slices"
	"sync"
	"testing"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/locus"
	"code.hybscloud.com/locus/internal/spec"
	"code.hybscloud.com/spin"
)

func TestConcurrentMixedHistory(t *testing.T) {
	for _, dim := range []int{2, 3} {
		t.Run(fmt.Sprintf("%dD", dim), func(t *testing.T) {
			const workers, moves, regions = 3, 160, 40
			type commit struct {
				version        locus.Version
				id             locus.ID
				shape          spec.Shape
				region, remove bool
			}
			type checkpoint struct {
				through locus.Version
				count   int
			}
			type observation struct {
				version locus.Version
				rows    map[locus.ID]locus.Shape
			}
			c := config(dim)
			c.Entities, c.Writers = 16, workers+1
			s := newSpace(t, c)
			random := rand.New(rand.NewPCG(127, uint64(dim)))
			entities := make(map[locus.ID]spec.Shape)
			var ids [workers]locus.ID
			var current [workers]locus.Shape
			for i := range 12 {
				shape := randomShape(random, dim, false)
				value := makeShape(t, shape)
				id, _ := insert(t, s, value)
				entities[id] = shape
				if i < workers {
					ids[i], current[i] = id, value
				}
			}
			area := spec.Shape{Dim: dim, Radius: 18}
			w, err := s.Watch(makeShape(t, area))
			if err != nil {
				t.Fatal(err)
			}
			base := w.Version()
			retained, err := s.Snapshot()
			if err != nil {
				t.Fatal(err)
			}
			defer retained.Release()
			all := region(t, 1000, dim)
			query := func(view locus.Snapshot) map[locus.ID]locus.Shape {
				cursor, err := view.Query(all)
				if err != nil {
					t.Fatal(err)
				}
				rows := make(map[locus.ID]locus.Shape)
				var out [2]locus.Entity
				for {
					n, err := cursor.Next(out[:], 3)
					for _, e := range out[:n] {
						if _, duplicate := rows[e.ID]; duplicate {
							t.Fatal("duplicate snapshot row")
						}
						rows[e.ID] = e.Shape
					}
					if err == nil {
						return rows
					}
					if err != iox.ErrMore {
						t.Fatal(err)
					}
				}
			}
			var inputs [workers][moves]spec.Shape
			var values [workers][moves]locus.Shape
			var logs [workers][]commit
			for i := range workers {
				logs[i] = make([]commit, 0, moves)
				for j := range moves {
					inputs[i][j] = randomShape(random, dim, false)
					values[i][j] = makeShape(t, inputs[i][j])
				}
			}
			stop, finished := make(chan struct{}), make(chan struct{})
			failures := make(chan error, workers)
			var producers sync.WaitGroup
			defer func() { close(stop); producers.Wait() }()
			for worker := range workers {
				producers.Go(func() {
					id, previous := ids[worker], current[worker]
					for i := range moves {
						var wait spin.Wait
						for {
							select {
							case <-stop:
								return
							default:
							}
							value := values[worker][i]
							var v locus.Version
							var err error
							switch i % 4 {
							case 2:
								v, err = s.Remove(id)
							case 3:
								id, v, err = s.Insert(value)
							default:
								v, err = s.Replace(id, value)
							}
							if err == iox.ErrWouldBlock {
								wait.Once()
								continue
							}
							if err != nil {
								failures <- err
								return
							}
							if i%4 >= 2 || value != previous {
								logs[worker] = append(logs[worker], commit{version: v, id: id,
									shape: inputs[worker][i], remove: i%4 == 2})
							}
							previous = value
							break
						}
					}
				})
			}
			go func() { producers.Wait(); close(finished) }()
			gotInitial := initial(t, w) // Writers may fill history while Initial pauses.
			wantInitial := membership(entities, area)
			if len(gotInitial) != len(wantInitial) {
				t.Fatal("mixed initial membership")
			}
			for id := range wantInitial {
				if gotInitial[id] != makeShape(t, entities[id]) {
					t.Fatal("initial member changed after activation")
				}
			}
			var events []locus.Change
			var checkpoints []checkpoint
			var snapshots []observation
			read := func() locus.Batch {
				var out [1]locus.Change
				batch, err := w.Read(out[:], 1)
				if err != nil && err != iox.ErrMore && err != iox.ErrWouldBlock {
					t.Fatal(err)
				}
				if err == nil && batch.Closed == 0 {
					t.Fatal("missing terminal cut")
				}
				events = append(events, out[:batch.Count]...)
				checkpoints = append(checkpoints, checkpoint{batch.Through, len(events)})
				return batch
			}
			var commits []commit
			var wait spin.Wait
			for step, changed, done := 0, 0, false; ; step++ {
				if step%64 == 0 && changed < regions {
					shape := spec.Shape{Dim: dim, Radius: 8 + int32(changed%2)*20}
					v, err := w.Region(makeShape(t, shape))
					if err == nil {
						commits = append(commits, commit{version: v, shape: shape, region: true})
						changed++
					} else if err != iox.ErrWouldBlock {
						t.Fatal(err)
					}
				}
				if step%127 == 0 {
					view, err := s.Snapshot()
					if err != nil {
						t.Fatal(err)
					}
					snapshots = append(snapshots, observation{view.Version(), query(view)})
					view.Release()
				}
				if batch := read(); batch.Closed != 0 {
					t.Fatal("open subscription closed")
				}
				select {
				case <-finished:
					done = true
				default:
				}
				if done && changed == regions {
					break
				}
				wait.Once()
			}
			close(failures)
			for err := range failures {
				t.Fatal(err)
			}
			cut, err := w.Close()
			if err != nil {
				t.Fatal(err)
			}
			for {
				batch := read()
				if batch.Closed != 0 {
					if batch.Closed != cut || batch.Through+1 != cut {
						t.Fatal("incorrect terminal prefix", batch, cut)
					}
					break
				}
			}
			checkView := func(rows map[locus.ID]locus.Shape) {
				if len(rows) != len(entities) {
					t.Fatal("snapshot census mismatch")
				}
				for id, shape := range entities {
					if rows[id] != makeShape(t, shape) {
						t.Fatal("snapshot differs from its committed version")
					}
				}
			}
			checkView(query(retained))
			retained.Release()
			for _, log := range logs {
				commits = append(commits, log...)
			}
			slices.SortFunc(commits, func(a, b commit) int { return cmp.Compare(a.version, b.version) })
			counts := map[locus.Version]int{base: 0}
			emitted, observed := 0, 0
			checkSnapshots := func(v locus.Version) {
				for observed < len(snapshots) && snapshots[observed].version == v {
					checkView(snapshots[observed].rows)
					observed++
				}
			}
			checkSnapshots(base)
			for i, change := range commits {
				if change.version != base+locus.Version(i)+1 {
					t.Fatal("missing or duplicate publication", change.version)
				}
				before := membership(entities, area)
				switch {
				case change.region:
					area = change.shape
				case change.remove:
					delete(entities, change.id)
				default:
					entities[change.id] = change.shape
				}
				after := membership(entities, area)
				want := make(map[locus.ID]locus.Kind)
				for id := range before {
					if !after[id] {
						want[id] = locus.Exit
					}
				}
				for id := range after {
					if !before[id] {
						want[id] = locus.Enter
					}
				}
				for emitted < len(events) && events[emitted].Version == change.version {
					event := events[emitted]
					if want[event.ID] != event.Kind {
						t.Fatal("unexpected or duplicate transition", event)
					}
					delete(want, event.ID)
					emitted++
				}
				if len(want) != 0 {
					t.Fatal("missing transitions", change.version, want)
				}
				counts[change.version] = emitted
				checkSnapshots(change.version)
			}
			if emitted != len(events) || observed != len(snapshots) {
				t.Fatal("observation outside the recorded history")
			}
			previous := base
			partial := false
			for _, check := range checkpoints {
				complete, exists := counts[check.through]
				if !exists || check.through < previous || check.count < complete {
					t.Fatal("invalid complete-through frontier", check)
				}
				if check.count > complete {
					partial = true
					if events[check.count-1].Version != check.through+1 {
						t.Fatal("partial output escaped its commit", check)
					}
				}
				previous = check.through
			}
			if !partial {
				t.Fatal("workload did not exercise partial region output")
			}
			if _, err := s.Close(); err != nil || !s.Settled() {
				t.Fatal("mixed workload did not settle", err)
			}
		})
	}
}
