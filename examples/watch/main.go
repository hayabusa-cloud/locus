// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package main

import (
	"fmt"
	"log"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/locus"
)

func main() {
	s, err := locus.New(locus.Config{
		Dimensions:    2,
		Entities:      1,
		Subscriptions: 1,
		Snapshots:     1,
		Writers:       1,
	})
	if err != nil {
		log.Fatal(err)
	}
	edge, err := locus.Point(10, 0)
	if err != nil {
		log.Fatal(err)
	}
	area, err := locus.Circle(0, 0, 10)
	if err != nil {
		log.Fatal(err)
	}
	id, _, err := s.Insert(edge)
	if err != nil {
		log.Fatal(err)
	}
	watch, err := s.Watch(area)
	if err != nil {
		log.Fatal(err)
	}
	view, err := s.Snapshot()
	if err != nil {
		log.Fatal(err)
	}

	outside, err := locus.Point(11, 0)
	if err != nil {
		log.Fatal(err)
	}
	moved, err := s.Replace(id, outside)
	if err != nil {
		log.Fatal(err)
	}
	fmt.Printf("moved outside at version %d\n", moved)

	// Initial reads the version at which Watch started. The point touched
	// the disk at that version, and the watch has kept its subsequent Exit.
	var members [1]locus.Entity
	for {
		n, err := watch.Initial(members[:], 1)
		fmt.Printf("initial members at version %d: %d\n", watch.Version(), n)
		if err == nil {
			break
		}
		if err != iox.ErrMore {
			log.Fatal(err)
		}
	}

	query, err := view.Query(area)
	if err != nil {
		log.Fatal(err)
	}
	for {
		n, err := query.Next(members[:], 1)
		fmt.Printf("snapshot matches at version %d: %d\n", view.Version(), n)
		if err == nil {
			break
		}
		if err != iox.ErrMore {
			log.Fatal(err)
		}
	}
	view.Release() // The query has finished reading this snapshot.

	if _, err := watch.Close(); err != nil {
		log.Fatal(err)
	}

	// The final Read can return the Exit and release the subscription slot
	// in the same call. Process the changes before checking err.
	var events [1]locus.Change
	for {
		batch, err := watch.Read(events[:], 1)
		for _, event := range events[:batch.Count] {
			switch event.Kind {
			case locus.Enter:
				fmt.Printf("Enter at version %d\n", event.Version)
			case locus.Exit:
				fmt.Printf("Exit at version %d\n", event.Version)
			}
		}
		if err == nil {
			fmt.Printf("closed at version %d, read through %d\n", batch.Closed, batch.Through)
			break
		}
		if err != iox.ErrMore {
			log.Fatal(err)
		}
	}
	if _, err := s.Close(); err != nil {
		log.Fatal(err)
	}
	fmt.Printf("settled: %v\n", s.Settled())
}
