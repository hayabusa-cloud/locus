// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package locus_test

import (
	"slices"
	"sync"
	"testing"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/locus"
	"code.hybscloud.com/spin"
)

func TestWatchAfterSeal(t *testing.T) {
	for _, dim := range []int{2, 3} {
		for _, capacity := range []int{0, 1} {
			c := config(dim)
			c.Subscriptions = capacity
			s := newSpace(t, c)
			q := point(t, 0, dim)
			var active locus.Subscription
			if capacity != 0 {
				var err error
				active, err = s.Watch(q)
				if err != nil {
					t.Fatal(err)
				}
			}
			if _, err := s.Watch(q); err != iox.ErrWouldBlock {
				t.Fatalf("Watch with no free slot (capacity %d): got %v, want %v", capacity, err, iox.ErrWouldBlock)
			}
			cut, err := s.Close()
			if err != nil {
				t.Fatal(err)
			}
			if _, err := s.Watch(q); err != locus.ErrClosed {
				t.Fatalf("sealed space with capacity %d: %v", capacity, err)
			}
			if capacity != 0 {
				initial(t, active)
				if _, err := active.Read(nil, 1); err != locus.ErrBudget {
					t.Fatalf("empty buffer at closing version: %v", err)
				}
				got, batch, err := changes(t, active)
				if err != nil || len(got) != 0 || batch.Closed != cut {
					t.Fatal(got, batch, err)
				}
			}
			if _, err := s.Watch(q); err != locus.ErrClosed || !s.Settled() {
				t.Fatal(err, s.Settled())
			}
		}
	}
}

func TestClosePreservesUnreadCrossing(t *testing.T) {
	for _, dim := range []int{2, 3} {
		s := newSpace(t, config(dim))
		a, b, c := point(t, 0, dim), point(t, 1, dim), point(t, 2, dim)
		id, _ := insert(t, s, a)
		watch := func(q locus.Shape) locus.Subscription {
			t.Helper()
			w, err := s.Watch(q)
			if err != nil {
				t.Fatal(err)
			}
			initial(t, w)
			return w
		}

		// The live watch reuses a slot with an earlier closing version.
		if err := watch(a).Cancel(); err != nil {
			t.Fatal(err)
		}
		live, draining, canceled := watch(c), watch(a), watch(a)
		exit, err := s.Replace(id, b)
		if err != nil {
			t.Fatal(err)
		}
		cut, err := draining.Close()
		if err != nil {
			t.Fatal(err)
		}
		if err := canceled.Cancel(); err != nil {
			t.Fatal(err)
		}

		// Reverse the last move after both closes, then move to a new point.
		if _, err := s.Replace(id, a); err != nil {
			t.Fatal(err)
		}
		enter, err := s.Replace(id, c)
		if err != nil {
			t.Fatal(err)
		}
		got, batch, err := changes(t, draining)
		if err != nil || batch.Closed != cut || batch.Through != exit ||
			len(got) != 1 || got[0] != (locus.Change{ID: id, Version: exit, Kind: locus.Exit}) {
			t.Fatal("draining watch", got, batch, err)
		}
		got, batch, err = changes(t, live)
		if err != iox.ErrWouldBlock || batch.Through != enter ||
			len(got) != 1 || got[0] != (locus.Change{ID: id, Version: enter, Kind: locus.Enter}) {
			t.Fatal("live watch", got, batch, err)
		}
		if err := live.Cancel(); err != nil {
			t.Fatal(err)
		}
	}
}

func TestReadReturnsFinalBatch(t *testing.T) {
	for _, tc := range []struct {
		name         string
		budget, room int
		closeWatch   bool
	}{
		{"VisitBudget", 1, 2, true},
		{"FullBuffer", 2, 1, true},
		{"SpaceClose", 1, 1, false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			s := newSpace(t, config(2))
			q := point(t, 0, 2)
			w, err := s.Watch(q)
			if err != nil {
				t.Fatal(err)
			}
			initial(t, w)
			id, added := insert(t, s, q)
			cut := added + 1
			if tc.closeWatch {
				if v, err := w.Close(); err != nil || v != cut {
					t.Fatal(v, err)
				}
			}
			if _, err := s.Close(); err != nil {
				t.Fatal(err)
			}
			var rows [2]locus.Change
			batch, err := w.Read(rows[:tc.room], tc.budget)
			if err != nil || batch != (locus.Batch{Count: 1, Through: added, Closed: cut}) ||
				rows[0] != (locus.Change{ID: id, Version: added, Kind: locus.Enter}) {
				t.Fatal(batch, err, rows[0])
			}
			if !s.Settled() {
				t.Fatal("final batch kept the subscription slot")
			}
		})
	}
}

func TestReadClosesAfterFinalSilentVisit(t *testing.T) {
	c := config(3)
	c.Entities, c.Subscriptions = 3, 1
	s := newSpace(t, c)
	q := point(t, 0, 3)
	var ids [3]locus.ID
	for i := range ids {
		ids[i], _ = insert(t, s, q)
	}
	w, err := s.Watch(point(t, 1, 3))
	if err != nil {
		t.Fatal(err)
	}
	initial(t, w)
	move, err := w.Region(q)
	if err != nil {
		t.Fatal(err)
	}
	cut, err := w.Close()
	if err != nil {
		t.Fatal(err)
	}
	var rows [3]locus.Change
	batch, err := w.Read(rows[:], 6)
	if err != iox.ErrMore || batch != (locus.Batch{Count: 3, Through: w.Version()}) {
		t.Fatal(batch, err)
	}
	for i, id := range ids {
		if rows[i] != (locus.Change{ID: id, Version: move, Kind: locus.Enter}) {
			t.Fatal(rows)
		}
	}
	// The fourth leaf is padding. Its visit completes the move and reaches the close.
	batch, err = w.Read(rows[:1], 1)
	if err != nil || batch != (locus.Batch{Through: move, Closed: cut}) {
		t.Fatal(batch, err)
	}
	next, err := s.Watch(q)
	if err != nil {
		t.Fatalf("reuse the only subscription slot: %v", err)
	}
	if _, err := w.Read(rows[:], 1); err != locus.ErrStale {
		t.Fatal(err)
	}
	if err := next.Cancel(); err != nil {
		t.Fatal(err)
	}
}

func TestSealedMutations(t *testing.T) {
	const owners = 16
	for _, dim := range []int{2, 3} {
		c := config(dim)
		c.Writers, c.Subscriptions = 1, owners
		s := newSpace(t, c)
		q := point(t, 0, dim)
		id, _ := insert(t, s, q)
		var subs [owners]locus.Subscription
		var cuts [owners]locus.Version
		for i := range subs {
			var err error
			subs[i], err = s.Watch(q)
			if err != nil {
				t.Fatal(err)
			}
			initial(t, subs[i])
			for j := 0; j < i; j++ {
				if cuts[j] == 0 {
					if _, _, err := changes(t, subs[j]); err != iox.ErrWouldBlock {
						t.Fatal(err)
					}
				}
			}
			if i%2 == 0 {
				cuts[i], err = subs[i].Close()
				if err != nil {
					t.Fatal(err)
				}
			}
		}
		seal, err := s.Close()
		if err != nil {
			t.Fatal(err)
		}
		start := make(chan struct{})
		var wg sync.WaitGroup
		for i, sub := range subs {
			if cuts[i] == 0 {
				cuts[i] = seal
			}
			wg.Go(func() {
				<-start
				for range 256 {
					if _, _, err := s.Insert(q); err != locus.ErrClosed {
						t.Errorf("Insert after seal: %v", err)
						return
					}
					if _, err := s.Replace(id, q); err != locus.ErrClosed {
						t.Errorf("Replace after seal: %v", err)
						return
					}
					if _, err := s.Remove(id); err != locus.ErrClosed {
						t.Errorf("Remove after seal: %v", err)
						return
					}
					if _, err := sub.Region(q); err != locus.ErrClosed {
						t.Errorf("Region after seal: %v", err)
						return
					}
					if cut, err := sub.Close(); err != nil || cut != cuts[i] {
						t.Errorf("Close after seal: (%d, %v), want cut %d", cut, err, cuts[i])
						return
					}
				}
				if err := sub.Cancel(); err != nil {
					t.Error(err)
				}
			})
		}
		close(start)
		wg.Wait()
		if !s.Settled() {
			t.Fatal("outstanding leases after cancellation")
		}
	}
}

func TestConcurrentSubscriptionCloses(t *testing.T) {
	const owners = 8
	for _, dim := range []int{2, 3} {
		c := config(dim)
		c.Entities, c.Writers, c.Subscriptions = 1, owners, owners
		s := newSpace(t, c)
		inside, outside := point(t, 0, dim), point(t, 1, dim)
		id, _ := insert(t, s, outside)
		for range 2 {
			var subs [owners]locus.Subscription
			for i := range subs {
				w, err := s.Watch(inside)
				if err != nil {
					t.Fatal(err)
				}
				initial(t, w)
				subs[i] = w
			}
			entry, err := s.Replace(id, inside)
			if err != nil {
				t.Fatal(err)
			}
			var cuts [owners]locus.Version
			var wg sync.WaitGroup
			start := make(chan struct{})
			for i, w := range subs {
				wg.Go(func() {
					<-start
					cut, err := w.Close()
					if err != nil {
						t.Error(err)
					}
					cuts[i] = cut
				})
			}
			close(start)
			wg.Wait()
			if _, err := s.Replace(id, outside); err != nil {
				t.Fatal(err)
			}
			for i, w := range subs {
				want := locus.Change{ID: id, Version: entry, Kind: locus.Enter}
				rows, batch, err := changes(t, w)
				if err != nil || !slices.Equal(rows, []locus.Change{want}) ||
					batch.Closed != cuts[i] || batch.Through+1 != cuts[i] {
					t.Fatal(i, rows, batch, cuts[i], err)
				}
			}
			slices.Sort(cuts[:])
			for i, cut := range cuts {
				if cut != entry+1+locus.Version(i) {
					t.Fatalf("cuts %v after version %d", cuts, entry)
				}
			}
		}
	}
}

func TestConcurrentSealCut(t *testing.T) {
	for trial := range 100 {
		dim := 2 + trial%2
		c := config(dim)
		c.Writers = 2
		s := newSpace(t, c)
		inside, outside := point(t, 0, dim), point(t, 20, dim)
		id, _ := insert(t, s, inside)
		w, err := s.Watch(region(t, 10, dim))
		if err != nil {
			t.Fatal(err)
		}
		view, err := s.Snapshot()
		if err != nil {
			t.Fatal(err)
		}
		var expected []locus.Change
		var cut locus.Version
		var wg sync.WaitGroup
		failures := make(chan error, 2)
		start := make(chan struct{})
		wg.Go(func() {
			<-start
			var wait spin.Wait
			for move := 0; move < 20; {
				shape, kind := outside, locus.Exit
				if move&1 != 0 {
					shape, kind = inside, locus.Enter
				}
				v, err := s.Replace(id, shape)
				if err == locus.ErrClosed {
					return
				}
				if err == iox.ErrWouldBlock {
					wait.Once()
					continue
				}
				if err != nil {
					failures <- err
					return
				}
				expected = append(expected, locus.Change{ID: id, Version: v, Kind: kind})
				move++
			}
		})
		wg.Go(func() {
			<-start
			var wait spin.Wait
			for {
				var err error
				cut, err = s.Close()
				if err == iox.ErrWouldBlock {
					wait.Once()
					continue
				}
				if err != nil {
					failures <- err
				}
				return
			}
		})
		close(start)
		wg.Wait()
		close(failures)
		for err := range failures {
			t.Fatal(err)
		}
		if got := initial(t, w); len(got) != 1 || got[id] != inside {
			t.Fatal("seal changed the activation view")
		}
		var actual []locus.Change
		var rows [1]locus.Change
		for {
			batch, err := w.Read(rows[:], 1)
			actual = append(actual, rows[:batch.Count]...)
			if err == nil {
				if batch.Closed != cut || batch.Through+1 != cut {
					t.Fatalf("closure %+v, cut %d", batch, cut)
				}
				break
			}
			if err != iox.ErrMore {
				t.Fatal(err)
			}
		}
		if !slices.Equal(actual, expected) {
			t.Fatalf("seal dropped or fabricated changes: got %v, want %v", actual, expected)
		}
		if entity, ok := view.Lookup(id); !ok || entity.Shape != inside {
			t.Fatal("seal revoked a snapshot")
		}
		if s.Settled() {
			t.Fatal("settled with a live view")
		}
		view.Release()
		if !s.Settled() {
			t.Fatal("not settled after return")
		}
	}
}

func TestConcurrentWatchReuse(t *testing.T) {
	c := config(3)
	c.Subscriptions, c.Writers = 1, 2
	s := newSpace(t, c)
	inside, outside := point(t, 0, 3), point(t, 20, 3)
	id, _ := insert(t, s, inside)
	area := region(t, 10, 3)
	var wg sync.WaitGroup
	failed := make(chan error, 1)
	wg.Go(func() {
		for move := range 3000 {
			shape := outside
			if move&1 != 0 {
				shape = inside
			}
			var wait spin.Wait
			for {
				_, err := s.Replace(id, shape)
				if err == iox.ErrWouldBlock {
					wait.Once()
					continue
				}
				if err != nil {
					failed <- err
					return
				}
				break
			}
		}
	})
	var previous locus.Subscription
	for range 1000 {
		var w locus.Subscription
		var wait spin.Wait
		for {
			var err error
			w, err = s.Watch(area)
			if err == iox.ErrWouldBlock {
				wait.Once()
				continue
			}
			if err != nil {
				t.Fatal(err)
			}
			break
		}
		// This alias must not cancel the next generation even during reclamation.
		if err := previous.Cancel(); err != nil {
			t.Fatal(err)
		}
		_ = initial(t, w)
		if err := w.Cancel(); err != nil {
			t.Fatal(err)
		}
		previous = w
	}
	wg.Wait()
	close(failed)
	for err := range failed {
		t.Fatal(err)
	}
}
