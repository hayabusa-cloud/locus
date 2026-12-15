// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

// Command bench measures how long updates take and when a subscription finishes
// reading each version. The benchmark collects timings outside the library.
package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"runtime"
	"slices"
	"sync"
	"sync/atomic"
	"time"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/locus"
	"code.hybscloud.com/spin"
)

type distribution struct{ P50, P99, P999 int64 }
type report struct {
	Go, OS, Arch, ReadBackoff                                   string
	Processors, Dimensions, Entities, Writers, Operations, Rate int
	ProvisionedBytes                                            uint64
	Attempts, CapacityRefusals                                  uint64
	Changes                                                     int
	DurationNS                                                  int64
	SuccessfulPerSecond                                         float64
	PublicationNS, CompletePrefixNS                             distribution
}

func quantiles(values []int64) distribution {
	slices.Sort(values)
	at := func(p int) int64 { return values[min(len(values)-1, (len(values)*p+999)/1000-1)] }
	return distribution{at(500), at(990), at(999)}
}

func run() error {
	operations := flag.Int("n", 10000, "successful mutations")
	entities := flag.Int("entities", 256, "provisioned and populated entities")
	writers := flag.Int("writers", 4, "concurrent callers")
	dim := flag.Int("dimensions", 3, "2 or 3")
	rate := flag.Int("rate", 0, "aggregate scheduled operations/second; zero uses closed-loop callers")
	flag.Parse()
	if *operations < *writers || *writers < 1 || *entities < *writers || *rate < 0 {
		return fmt.Errorf("invalid workload sizes")
	}
	s, err := locus.New(locus.Config{Dimensions: *dim, Entities: *entities, Subscriptions: 1, Snapshots: 1, Writers: *writers})
	if err != nil {
		return err
	}
	makePoint := func(x int32) (locus.Shape, error) {
		if *dim == 2 {
			return locus.Point(x, 0)
		}
		return locus.Point3(x, 0, 0)
	}
	inside, outside := make([]locus.Shape, *writers), make([]locus.Shape, *writers)
	ids := make([]locus.ID, *writers)
	for i := range *entities {
		shape, err := makePoint(int32(i))
		if err != nil {
			return err
		}
		id, _, err := s.Insert(shape)
		if err != nil {
			return err
		}
		if i < *writers {
			ids[i], inside[i] = id, shape
			outside[i], err = makePoint(int32(*entities + i + 100))
			if err != nil {
				return err
			}
		}
	}
	var area locus.Shape
	if *dim == 2 {
		area, err = locus.Circle(0, 0, int32(*entities))
	} else {
		area, err = locus.Sphere(0, 0, 0, int32(*entities))
	}
	if err != nil {
		return err
	}
	w, err := s.Watch(area)
	if err != nil {
		return err
	}
	var initial [64]locus.Entity
	for {
		_, err = w.Initial(initial[:], 1024)
		if err == nil {
			break
		}
		if err != iox.ErrMore {
			return err
		}
	}
	base := uint64(w.Version())
	starts, finishes, prefixes := make([]int64, *operations+1), make([]int64, *operations+1), make([]int64, *operations+1)
	var attempts, refusals atomic.Uint64
	var producers sync.WaitGroup
	finished := make(chan struct{})
	failures := make(chan error, *writers)
	origin := time.Now()
	for worker := range *writers {
		producers.Go(func() {
			var wait spin.Wait
			for index := worker; index < *operations; index += *writers {
				start := time.Since(origin).Nanoseconds()
				if *rate > 0 {
					start = int64(index) * int64(time.Second) / int64(*rate)
					if pause := time.Until(origin.Add(time.Duration(start))); pause > 0 {
						time.Sleep(pause)
					}
				}
				shape := outside[worker]
				if (index / *writers)&1 != 0 {
					shape = inside[worker]
				}
				for {
					attempts.Add(1)
					v, err := s.Replace(ids[worker], shape)
					if err == iox.ErrWouldBlock {
						refusals.Add(1)
						wait.Once()
						continue
					}
					if err != nil {
						failures <- err
						return
					}
					at := uint64(v) - base
					starts[at], finishes[at] = start, time.Since(origin).Nanoseconds()
					wait.Reset()
					break
				}
			}
		})
	}
	go func() { producers.Wait(); close(finished) }()
	var events [64]locus.Change
	var wait spin.Wait
	through, changes := base, 0
	for through-base < uint64(*operations) {
		batch, err := w.Read(events[:], 1024)
		if err != iox.ErrMore && err != iox.ErrWouldBlock {
			return fmt.Errorf("read: %w", err)
		}
		// A caught-up read may still deliver changes or finish a quiet version.
		idle := err == iox.ErrWouldBlock && batch.Count == 0 && uint64(batch.Through) == through
		changes += batch.Count
		stamp := time.Since(origin).Nanoseconds()
		for through < uint64(batch.Through) {
			through++
			prefixes[through-base] = stamp
		}
		if idle {
			select {
			case failure := <-failures:
				return failure
			default:
			}
			wait.Once()
		} else {
			wait.Reset()
		}
	}
	<-finished
	duration := time.Since(origin)
	if err := w.Cancel(); err != nil {
		return err
	}
	publication, completion := make([]int64, *operations), make([]int64, *operations)
	for i := range *operations {
		publication[i] = finishes[i+1] - starts[i+1]
		completion[i] = prefixes[i+1] - starts[i+1]
	}
	result := report{Go: runtime.Version(), OS: runtime.GOOS, Arch: runtime.GOARCH, Processors: runtime.GOMAXPROCS(0),
		Dimensions: *dim, Entities: *entities, Writers: *writers, Operations: *operations, Rate: *rate, ReadBackoff: "idle",
		ProvisionedBytes: s.Bytes(), Attempts: attempts.Load(), CapacityRefusals: refusals.Load(), Changes: changes,
		DurationNS: duration.Nanoseconds(), SuccessfulPerSecond: float64(*operations) / duration.Seconds(),
		PublicationNS: quantiles(publication), CompletePrefixNS: quantiles(completion)}
	return json.NewEncoder(os.Stdout).Encode(result)
}

func main() {
	if err := run(); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
