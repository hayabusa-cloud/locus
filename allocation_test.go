// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package locus_test

import (
	"runtime"
	"testing"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/locus"
)

func exercise(s *locus.Space, a, b, q locus.Shape, rows []locus.Entity, events []locus.Change) error {
	id, _, err := s.Insert(a)
	if err != nil {
		return err
	}
	v, err := s.Snapshot()
	if err != nil {
		return err
	}
	query, err := v.Query(q)
	if err != nil {
		return err
	}
	for {
		_, err = query.Next(rows, 256)
		if err != iox.ErrMore {
			break
		}
	}
	if err != nil {
		return err
	}
	w, err := s.Watch(q)
	if err != nil {
		return err
	}
	for {
		_, err = w.Initial(rows, 256)
		if err != iox.ErrMore {
			break
		}
	}
	if err != nil {
		return err
	}
	if _, err = s.Replace(id, b); err != nil {
		return err
	}
	if _, err = w.Region(b); err != nil {
		return err
	}
	for {
		_, err = w.Read(events, 256)
		if err != iox.ErrMore {
			break
		}
	}
	if err != iox.ErrWouldBlock {
		return err
	}
	if _, err = w.Close(); err != nil {
		return err
	}
	for {
		_, err = w.Read(events, 256)
		if err != iox.ErrMore {
			break
		}
	}
	if err != nil {
		return err
	}
	v.Release()
	_, err = s.Remove(id)
	return err
}

func TestHotPathsAllocateNothing(t *testing.T) {
	previous := runtime.GOMAXPROCS(1)
	defer runtime.GOMAXPROCS(previous)
	for _, dim := range []int{2, 3} {
		s := newSpace(t, config(dim))
		a, b, q := point(t, 0, dim), point(t, 20, dim), region(t, 10, dim)
		var rows [32]locus.Entity
		var events [32]locus.Change
		var before, after runtime.MemStats
		runtime.ReadMemStats(&before)
		err := exercise(s, a, b, q, rows[:], events[:])
		runtime.ReadMemStats(&after)
		if err != nil {
			t.Fatal(err)
		}
		if after.Mallocs != before.Mallocs {
			t.Fatalf("first use: %d allocations", after.Mallocs-before.Mallocs)
		}
		allocations := testing.AllocsPerRun(200, func() {
			if err := exercise(s, a, b, q, rows[:], events[:]); err != nil {
				panic(err)
			}
		})
		if allocations != 0 {
			t.Fatalf("steady state: %v allocations", allocations)
		}
		w, err := s.Watch(q)
		if err != nil {
			t.Fatal(err)
		}
		runtime.ReadMemStats(&before)
		err = w.Cancel()
		_, sealErr := s.Close()
		runtime.ReadMemStats(&after)
		if err != nil || sealErr != nil {
			t.Fatal(err, sealErr)
		}
		if after.Mallocs != before.Mallocs {
			t.Fatal("cancellation or closure allocated")
		}
	}
}
