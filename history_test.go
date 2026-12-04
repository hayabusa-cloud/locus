// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package locus_test

import (
	"fmt"
	"math/rand/v2"
	"slices"
	"testing"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/locus"
	"code.hybscloud.com/locus/internal/spec"
)

func membership(entities map[locus.ID]spec.Shape, region spec.Shape) map[locus.ID]bool {
	result := make(map[locus.ID]bool)
	for id, shape := range entities {
		if spec.Intersects(shape, region) {
			result[id] = true
		}
	}
	return result
}

func TestPopulationWatch(t *testing.T) {
	lo := [3]int32{-locus.Limit, -locus.Limit, -locus.Limit}
	hi := [3]int32{locus.Limit, locus.Limit, locus.Limit}
	for _, dim := range []int{2, 3} {
		for _, update := range []string{"resize", "remove"} {
			t.Run(fmt.Sprintf("%dD/%s", dim, update), func(t *testing.T) {
				c := config(dim)
				c.Entities, c.Subscriptions = 1, 2
				s := newSpace(t, c)
				ball := spec.Shape{Dim: dim, A: hi, Radius: locus.Limit}
				shape := makeShape(t, ball)
				id, _ := insert(t, s, shape)
				local, err := s.Watch(point(t, 0, dim))
				if err != nil {
					t.Fatal(err)
				}
				population, err := s.Watch(makeShape(t, spec.Shape{Dim: dim, Box: true, A: lo, B: hi}))
				if err != nil {
					t.Fatal(err)
				}
				if got := initial(t, local); len(got) != 0 {
					t.Fatalf("origin members %v", got)
				}
				if got := initial(t, population); len(got) != 1 || got[id] != shape {
					t.Fatalf("population members %v", got)
				}

				check := func(w locus.Subscription, through locus.Version, want ...locus.Change) {
					t.Helper()
					got, batch, err := changes(t, w)
					if err != iox.ErrWouldBlock || batch.Through != through || !slices.Equal(got, want) {
						t.Fatalf("through %v got %v, batch %+v, err %v, want %v", through, got, batch, err, want)
					}
				}
				check(local, population.Version())
				var v locus.Version
				if update == "resize" {
					ball.Radius--
					v, err = s.Replace(id, makeShape(t, ball))
				} else {
					v, err = s.Remove(id)
				}
				if err != nil || v != population.Version()+1 {
					t.Fatalf("update version %v, err %v", v, err)
				}
				check(local, v)
				if update == "resize" {
					check(population, v)
				} else {
					check(population, v, locus.Change{ID: id, Version: v, Kind: locus.Exit})
					fresh, v := insert(t, s, shape)
					check(local, v)
					check(population, v, locus.Change{ID: fresh, Version: v, Kind: locus.Enter})
				}
				for _, w := range []locus.Subscription{local, population} {
					if err := w.Cancel(); err != nil {
						t.Fatal(err)
					}
				}
			})
		}
	}
}

func TestRandomHistoryOracle(t *testing.T) {
	for _, dim := range []int{2, 3} {
		s := newSpace(t, config(dim))
		random := rand.New(rand.NewPCG(37, uint64(dim)))
		entities := make(map[locus.ID]spec.Shape)
		ids := make([]locus.ID, 0, 32)
		for range 20 {
			shape := randomShape(random, dim, false)
			id, _ := insert(t, s, makeShape(t, shape))
			entities[id] = shape
			ids = append(ids, id)
		}
		query := randomShape(random, dim, false)
		w, err := s.Watch(makeShape(t, query))
		if err != nil {
			t.Fatal(err)
		}
		old := membership(entities, query)
		gotInitial := initial(t, w)
		if len(old) != len(gotInitial) {
			t.Fatal("initial oracle mismatch")
		}
		for id := range old {
			if _, ok := gotInitial[id]; !ok {
				t.Fatal("missing initial member")
			}
		}
		for step := range 2000 {
			var v locus.Version
			slot := random.IntN(len(ids))
			id := ids[slot]
			switch random.IntN(5) {
			case 0:
				query = randomShape(random, dim, step%11 == 0)
				v, err = w.Region(makeShape(t, query))
			case 1:
				v, err = s.Remove(id)
				delete(entities, id)
			default:
				shape := randomShape(random, dim, step%11 == 0)
				v, err = s.Replace(id, makeShape(t, shape))
				entities[id] = shape
			}
			if err != nil {
				t.Fatal(err)
			}
			next := membership(entities, query)
			got, batch, err := changes(t, w)
			if err != iox.ErrWouldBlock || batch.Through != v {
				t.Fatal(step, batch, err)
			}
			want := make(map[locus.ID]locus.Kind)
			for id := range old {
				if !next[id] {
					want[id] = locus.Exit
				}
			}
			for id := range next {
				if !old[id] {
					want[id] = locus.Enter
				}
			}
			if len(got) != len(want) {
				t.Fatalf("dim %d step %d got=%v want=%v", dim, step, got, want)
			}
			for _, event := range got {
				if want[event.ID] != event.Kind || event.Version != v {
					t.Fatal(step, event)
				}
				delete(want, event.ID)
			}
			old = next
			if _, present := entities[id]; !present {
				shape := randomShape(random, dim, false)
				fresh, fv := insert(t, s, makeShape(t, shape))
				entities[fresh], ids[slot] = shape, fresh
				got, batch, err := changes(t, w)
				if err != iox.ErrWouldBlock || batch.Through != fv {
					t.Fatal(batch, err)
				}
				hit := spec.Intersects(shape, query)
				if hit {
					if len(got) != 1 || got[0] != (locus.Change{ID: fresh, Version: fv, Kind: locus.Enter}) {
						t.Fatal(got)
					}
					old[fresh] = true
				} else if len(got) != 0 {
					t.Fatal(got)
				}
			}
			if step%17 == 0 {
				snap, err := s.Snapshot()
				if err != nil {
					t.Fatal(err)
				}
				cursor, err := snap.Query(makeShape(t, query))
				if err != nil {
					t.Fatal(err)
				}
				seen := make(map[locus.ID]bool)
				var rows [3]locus.Entity
				for {
					n, err := cursor.Next(rows[:], 4)
					for _, e := range rows[:n] {
						if seen[e.ID] || !old[e.ID] {
							t.Fatal("query candidate mismatch")
						}
						seen[e.ID] = true
					}
					if err == nil {
						break
					}
					if err != iox.ErrMore {
						t.Fatal(err)
					}
				}
				if len(seen) != len(old) {
					t.Fatal("query omission")
				}
				snap.Release()
			}
		}
		if err := w.Cancel(); err != nil {
			t.Fatal(err)
		}
	}
}
