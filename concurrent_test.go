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

func TestConcurrentPublicationHistory(t *testing.T) {
	const writers, moves = 4, 300
	c := config(3)
	s := newSpace(t, c)
	inside, outside := point(t, 0, 3), point(t, 20, 3)
	var ids [writers]locus.ID
	for i := range ids {
		ids[i], _ = insert(t, s, inside)
	}
	w, err := s.Watch(region(t, 10, 3))
	if err != nil {
		t.Fatal(err)
	}
	if got := initial(t, w); len(got) != writers {
		t.Fatal(got)
	}
	var log [writers][moves]locus.Change
	var wg sync.WaitGroup
	start := make(chan struct{})
	finished := make(chan struct{})
	errors := make(chan error, writers+2)
	for worker := range writers {
		wg.Go(func() {
			<-start
			for move := range moves {
				shape, kind := outside, locus.Exit
				if move&1 != 0 {
					shape, kind = inside, locus.Enter
				}
				var wait spin.Wait
				for {
					v, err := s.Replace(ids[worker], shape)
					if err == iox.ErrWouldBlock {
						wait.Once()
						continue
					}
					if err != nil {
						errors <- err
						return
					}
					log[worker][move] = locus.Change{ID: ids[worker], Version: v, Kind: kind}
					break
				}
			}
		})
	}
	go func() { wg.Wait(); close(finished) }()
	close(start)
	var actual []locus.Change
	var rows [7]locus.Change
	closing := false
	for {
		if !closing {
			select {
			case <-finished:
				if _, err := w.Close(); err != nil {
					t.Fatal(err)
				}
				closing = true
			default:
			}
		}
		batch, err := w.Read(rows[:], 13)
		actual = append(actual, rows[:batch.Count]...)
		if err == nil {
			break
		}
		if err != iox.ErrMore && err != iox.ErrWouldBlock {
			t.Fatal(err)
		}
	}
	wg.Wait()
	close(errors)
	for err := range errors {
		t.Fatal(err)
	}
	expected := make([]locus.Change, 0, writers*moves)
	for i := range writers {
		expected = append(expected, log[i][:]...)
	}
	slices.SortFunc(expected, func(a, b locus.Change) int {
		if a.Version < b.Version {
			return -1
		}
		if a.Version > b.Version {
			return 1
		}
		return 0
	})
	if !slices.Equal(actual, expected) {
		t.Fatalf("concurrent history mismatch: got %d, want %d", len(actual), len(expected))
	}
}

func TestWatchActivationRace(t *testing.T) {
	s := newSpace(t, config(2))
	inside, outside := point(t, 0, 2), point(t, 20, 2)
	id, _ := insert(t, s, inside)
	q := region(t, 10, 2)
	for range 150 {
		if _, err := s.Replace(id, inside); err != nil {
			t.Fatal(err)
		}
		var w locus.Subscription
		var moved locus.Version
		var moveErr, watchErr error
		var wg sync.WaitGroup
		wg.Go(func() { moved, moveErr = s.Replace(id, outside) })
		wg.Go(func() { w, watchErr = s.Watch(q) })
		wg.Wait()
		if moveErr != nil || watchErr != nil {
			t.Fatal(moveErr, watchErr)
		}
		initialSet := initial(t, w)
		got, _, err := changes(t, w)
		if err != iox.ErrWouldBlock {
			t.Fatal(err)
		}
		if w.Version() < moved {
			if len(initialSet) != 1 || len(got) != 1 || got[0] != (locus.Change{ID: id, Version: moved, Kind: locus.Exit}) {
				t.Fatal("activation gap", initialSet, got)
			}
		} else if len(initialSet) != 0 || len(got) != 0 {
			t.Fatal("post-move activation duplicated history")
		}
		if err := w.Cancel(); err != nil {
			t.Fatal(err)
		}
	}
}

func TestConcurrentSnapshotReclamation(t *testing.T) {
	c := config(2)
	c.Entities = 1
	s := newSpace(t, c)
	first, _ := insert(t, s, point(t, 0, 2))
	shapes := [2]locus.Shape{point(t, 0, 2), point(t, 1, 2)}
	q := region(t, 10, 2)
	var wg sync.WaitGroup
	for range 4 {
		wg.Go(func() {
			for range 1500 {
				v, err := s.Snapshot()
				if err == iox.ErrWouldBlock {
					continue
				}
				if err != nil {
					t.Error(err)
					return
				}
				cursor, err := v.Query(q)
				if err != nil {
					t.Error(err)
					return
				}
				var out [1]locus.Entity
				n, err := cursor.Next(out[:], 1)
				want := shapes[(uint64(v.Version())-2)%2]
				if err != nil || n != 1 || out[0].ID != first || out[0].Shape != want {
					t.Error("reclaimed or mixed snapshot", v.Version(), n, err)
				}
				v.Release()
			}
		})
	}
	for move := range 3000 {
		for {
			_, err := s.Replace(first, shapes[(move+1)%2])
			if err == iox.ErrWouldBlock {
				continue
			}
			if err != nil {
				t.Fatal(err)
			}
			break
		}
	}
	wg.Wait()
}
