// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package locus_test

import (
	"fmt"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/locus"
)

// One match settles an occupancy question, even if the search could continue.
func ExampleSnapshot_Query() {
	s, err := locus.New(locus.Config{Dimensions: 2, Entities: 2, Snapshots: 1, Writers: 1})
	if err != nil {
		panic(err)
	}
	for _, x := range []int32{-1, 1} {
		disk, err := locus.Circle(x, 0, 1)
		if err != nil {
			panic(err)
		}
		if _, _, err := s.Insert(disk); err != nil {
			panic(err)
		}
	}

	// Both disks touch the origin. The first visit checks the root of the tree.
	origin, err := locus.Point(0, 0)
	if err != nil {
		panic(err)
	}
	view, err := s.Snapshot()
	if err != nil {
		panic(err)
	}
	cursor, err := view.Query(origin)
	if err != nil {
		panic(err)
	}
	var hit [1]locus.Entity
	for {
		n, err := cursor.Next(hit[:], 1)
		if n > 0 {
			fmt.Println("occupied")
			break
		}
		if err == nil {
			fmt.Println("empty")
			break
		}
		if err != iox.ErrMore {
			panic(err)
		}
		fmt.Println("still searching")
	}
	view.Release()
	if _, err := s.Close(); err != nil {
		panic(err)
	}
	// Output:
	// still searching
	// occupied
}

// Expanding a region can produce several changes at a single version.
func ExampleSubscription_Read() {
	s, err := locus.New(locus.Config{
		Dimensions:    2,
		Entities:      2,
		Subscriptions: 1,
		Snapshots:     1,
		Writers:       1,
	})
	if err != nil {
		panic(err)
	}
	for _, x := range []int32{-1, 1} {
		p, err := locus.Point(x, 0)
		if err != nil {
			panic(err)
		}
		if _, _, err := s.Insert(p); err != nil {
			panic(err)
		}
	}

	center, err := locus.Point(0, 0)
	if err != nil {
		panic(err)
	}
	watch, err := s.Watch(center)
	if err != nil {
		panic(err)
	}
	// Three visits cover the root and both leaves in this space.
	var initial [2]locus.Entity
	members, err := watch.Initial(initial[:], 3)
	if err != nil {
		panic(err)
	}
	fmt.Printf("version %d has %d members\n", watch.Version(), members)

	disk, err := locus.Circle(0, 0, 1)
	if err != nil {
		panic(err)
	}
	expanded, err := watch.Region(disk)
	if err != nil {
		panic(err)
	}

	// Only one change fits per call. Count it even when Read reports a pause.
	var dst [1]locus.Change
	for {
		batch, err := watch.Read(dst[:], 3)
		for _, change := range dst[:batch.Count] {
			if change.Kind == locus.Enter {
				members++
			} else {
				members--
			}
			fmt.Printf("change at %d, checked through %d\n", change.Version, batch.Through)
		}
		// The count is complete only after both entries. No other writers run here.
		if batch.Through == expanded {
			fmt.Printf("version %d has %d members\n", expanded, members)
		}
		if err == iox.ErrMore {
			continue
		}
		if err != iox.ErrWouldBlock {
			panic(err)
		}
		// The watch has caught up. Cancel it because we need no future updates.
		break
	}
	if err := watch.Cancel(); err != nil {
		panic(err)
	}
	if _, err := s.Close(); err != nil {
		panic(err)
	}
	// Output:
	// version 4 has 0 members
	// change at 5, checked through 4
	// change at 5, checked through 5
	// version 5 has 2 members
}
