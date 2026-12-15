// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package locus_test

import (
	"fmt"
	"testing"
	"time"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/locus"
	"code.hybscloud.com/locus/internal/spec"
)

var benchmarkCount int

func benchmarkQuery(b *testing.B, s *locus.Space, q locus.Shape) int {
	var rows [64]locus.Entity
	run := func(budget int) (matches, calls int) {
		view, err := s.Snapshot()
		if err != nil {
			b.Fatal(err)
		}
		cursor, err := view.Query(q)
		if err != nil {
			b.Fatal(err)
		}
		for {
			n, err := cursor.Next(rows[:], budget)
			matches += n
			calls++
			if err == nil {
				view.Release()
				return matches, calls
			}
			if err != iox.ErrMore {
				b.Fatal(err)
			}
		}
	}
	_, visits := run(1)
	b.ReportAllocs()
	var matches int
	for b.Loop() {
		matches, _ = run(512)
	}
	b.ReportMetric(float64(visits), "visits/op")
	return matches
}

func BenchmarkRegion(b *testing.B) {
	for _, dim := range []int{2, 3} {
		for _, move := range []struct {
			name     string
			from, to locus.Shape
			events   int
		}{
			{"Unchanged", watchBox(b, dim, 0, 128), watchBox(b, dim, 0, 129), 0},
			{"Crossing", watchBox(b, dim, 0, 128), watchBox(b, dim, 0, 96), 31},
			{"Enclosed", region(b, 129, dim), region(b, 128, dim), 0},
			{"BallCrossing", region(b, 128, dim), region(b, 96, dim), 63},
		} {
			b.Run(fmt.Sprintf("%dD/%s", dim, move.name), func(b *testing.B) {
				c := config(dim)
				c.Entities, c.Subscriptions, c.Writers = 256, 1, 1
				s := newSpace(b, c)
				for x := int32(-128); x < 128; x++ {
					insert(b, s, point(b, x, dim))
				}
				current, next := move.from, move.to
				w, err := s.Watch(current)
				if err != nil {
					b.Fatal(err)
				}
				initial(b, w)
				var rows [32]locus.Change
				calls := 0
				b.ReportAllocs()
				for b.Loop() {
					v, err := w.Region(next)
					if err != nil {
						b.Fatal(err)
					}
					count := 0
					for {
						batch, err := w.Read(rows[:], 32)
						calls++
						count += batch.Count
						if err == iox.ErrMore {
							continue
						}
						if err != iox.ErrWouldBlock || batch.Through != v || count != move.events {
							b.Fatal(batch, err, count)
						}
						break
					}
					current, next = next, current
				}
				b.ReportMetric(float64(calls)/float64(b.N), "reads/op")
				if err := w.Cancel(); err != nil {
					b.Fatal(err)
				}
			})
		}
	}
}

func BenchmarkQuery(b *testing.B) {
	for _, dim := range []int{2, 3} {
		for _, count := range []int{256, 4096} {
			b.Run(fmt.Sprintf("%dD/%d", dim, count), func(b *testing.B) {
				c := config(dim)
				c.Entities, c.Writers = count, 1
				s := newSpace(b, c)
				ids := make([]locus.ID, count)
				for i := range ids {
					x, y, z := int32(i%64)*10, int32(i/64)*10, int32(i%17)*10
					var shape locus.Shape
					var err error
					if dim == 2 {
						shape, err = locus.Circle(x, y, 2)
					} else {
						shape, err = locus.Sphere(x, y, z, 2)
					}
					if err != nil {
						b.Fatal(err)
					}
					ids[i], _ = insert(b, s, shape)
				}
				q := region(b, 80, dim)
				b.Run("Index", func(b *testing.B) {
					benchmarkCount = benchmarkQuery(b, s, q)
				})
				b.Run("Census", func(b *testing.B) {
					b.ReportAllocs()
					for b.Loop() {
						view, err := s.Snapshot()
						if err != nil {
							b.Fatal(err)
						}
						count := 0
						for _, id := range ids {
							if row, ok := view.Lookup(id); ok && row.Shape.Intersects(q) {
								count++
							}
						}
						view.Release()
						benchmarkCount = count
					}
				})
			})
		}
	}
}

func BenchmarkQuerySparse(b *testing.B) {
	for _, live := range []int{1, 5} {
		b.Run(fmt.Sprintf("%dof1024", live), func(b *testing.B) {
			c := config(2)
			c.Entities = 1024
			s := newSpace(b, c)
			q := point(b, 0, 2)
			for range live {
				insert(b, s, q)
			}
			if got := benchmarkQuery(b, s, q); got != live {
				b.Fatalf("got %d matches, want %d", got, live)
			}
		})
	}
}

func BenchmarkQueryExtent(b *testing.B) {
	for _, dim := range []int{2, 3} {
		c := config(dim)
		c.Entities = 256
		s := newSpace(b, c)
		for i := range c.Entities {
			p := [3]int32{70 + int32(i%16), 70 + int32(i/16), 0}
			insert(b, s, makeShape(b, spec.Shape{Dim: dim, A: p}))
		}
		box := spec.Shape{Dim: dim, Box: true, A: [3]int32{-90, -90, -90}, B: [3]int32{90, 90, 90}}
		for _, tc := range []struct {
			name string
			q    locus.Shape
			want int
		}{
			{"Corner", region(b, 90, dim), 0},
			{"RoundCover", region(b, 130, dim), c.Entities},
			{"BoxCover", makeShape(b, box), c.Entities},
			{"AxisMiss", point(b, -100, dim), 0},
		} {
			b.Run(fmt.Sprintf("%dD/%s", dim, tc.name), func(b *testing.B) {
				if got := benchmarkQuery(b, s, tc.q); got != tc.want {
					b.Fatalf("got %d matches, want %d", got, tc.want)
				}
			})
		}
	}
}

func BenchmarkInsertBlocked(b *testing.B) {
	for _, capacity := range []int{64, 2048} {
		b.Run(fmt.Sprint(capacity), func(b *testing.B) {
			s := newSpace(b, locus.Config{Dimensions: 2, Entities: capacity, Snapshots: 3, Writers: 1})
			p := point(b, 0, 2)
			anchor, _ := insert(b, s, p)
			for range capacity - 2 {
				insert(b, s, p)
			}
			last, _ := insert(b, s, p)
			blocked := func(b *testing.B) {
				b.ReportAllocs()
				for b.Loop() {
					if _, _, err := s.Insert(p); err != iox.ErrWouldBlock {
						b.Fatal(err)
					}
				}
			}
			b.Run("Full", blocked)
			if _, err := s.Remove(last); err != nil {
				b.Fatal(err)
			}
			for i := range 3 {
				view, err := s.Snapshot()
				if err != nil {
					b.Fatal(err)
				}
				defer view.Release()
				if _, err := s.Replace(anchor, point(b, int32(i+1), 2)); err != nil {
					b.Fatal(err)
				}
			}
			b.Run("Pinned", blocked)
		})
	}
}

func BenchmarkReplace(b *testing.B) {
	for _, dim := range []int{2, 3} {
		b.Run(fmt.Sprintf("%dD", dim), func(b *testing.B) {
			c := config(dim)
			c.Entities, c.Writers = 256, 1
			s := newSpace(b, c)
			a, q := point(b, 0, dim), point(b, 100, dim)
			id, _ := insert(b, s, a)
			b.ReportAllocs()
			for b.Loop() {
				if _, err := s.Replace(id, q); err != nil {
					b.Fatal(err)
				}
				a, q = q, a
			}
		})
	}
}

func BenchmarkReplacePopulated(b *testing.B) {
	for _, dim := range []int{2, 3} {
		for _, move := range []string{"SameRank", "AcrossRanks"} {
			b.Run(fmt.Sprintf("%dD/%s", dim, move), func(b *testing.B) {
				c := config(dim)
				c.Entities, c.Writers = 256, 1
				s := newSpace(b, c)
				a, q := point(b, 0, dim), region(b, 1, dim)
				id, _ := insert(b, s, a)
				for i := 1; i < c.Entities; i++ {
					insert(b, s, point(b, int32(i)*4096, dim))
				}
				if move == "AcrossRanks" {
					q = point(b, int32(c.Entities)*4096, dim)
				}
				b.ReportAllocs()
				for b.Loop() {
					if _, err := s.Replace(id, q); err != nil {
						b.Fatal(err)
					}
					a, q = q, a
				}
			})
		}
	}
}

func BenchmarkReplaceAfterCancel(b *testing.B) {
	for _, dim := range []int{2, 3} {
		for _, used := range []int{0, 1024} {
			b.Run(fmt.Sprintf("%dD/%d", dim, used), func(b *testing.B) {
				c := config(dim)
				c.Entities, c.Subscriptions, c.Writers = 256, 1024, 1
				s := newSpace(b, c)
				watches := make([]locus.Subscription, used)
				for i := range watches {
					w, err := s.Watch(region(b, 1, dim))
					if err != nil {
						b.Fatal(err)
					}
					initial(b, w)
					watches[i] = w
				}
				for _, w := range watches {
					if err := w.Cancel(); err != nil {
						b.Fatal(err)
					}
				}
				// Each update introduces one endpoint absent from the previous move.
				a, p, q := point(b, 0, dim), point(b, 1, dim), point(b, 2, dim)
				id, _ := insert(b, s, a)
				b.ReportAllocs()
				for b.Loop() {
					if _, err := s.Replace(id, p); err != nil {
						b.Fatal(err)
					}
					a, p, q = p, q, a
				}
			})
		}
	}
}

func BenchmarkObserve(b *testing.B) {
	for _, dim := range []int{2, 3} {
		b.Run(fmt.Sprintf("%dD", dim), func(b *testing.B) {
			c := config(dim)
			c.Entities, c.Writers = 256, 1
			s := newSpace(b, c)
			a, q := point(b, 0, dim), point(b, 100, dim)
			id, _ := insert(b, s, a)
			w, err := s.Watch(region(b, 10, dim))
			if err != nil {
				b.Fatal(err)
			}
			initial(b, w)
			var events [1]locus.Change
			b.ReportAllocs()
			for b.Loop() {
				if _, err := s.Replace(id, q); err != nil {
					b.Fatal(err)
				}
				batch, err := w.Read(events[:], 1)
				if batch.Count != 1 || err != iox.ErrWouldBlock {
					b.Fatal(batch, err)
				}
				a, q = q, a
			}
			if err := w.Cancel(); err != nil {
				b.Fatal(err)
			}
		})
	}
}

func BenchmarkReadQuiet(b *testing.B) {
	const versions = 4096
	for _, budget := range []int{1, 32, versions} {
		b.Run(fmt.Sprintf("Budget%d", budget), func(b *testing.B) {
			s := newSpace(b, locus.Config{Dimensions: 2, Entities: 1, Subscriptions: 1, Snapshots: 1, Writers: 1})
			current, next := point(b, 1, 2), point(b, 2, 2)
			id, _ := insert(b, s, current)
			w, err := s.Watch(point(b, 0, 2))
			if err != nil {
				b.Fatal(err)
			}
			initial(b, w)
			through := w.Version()
			var row [1]locus.Change
			var drain time.Duration
			b.ReportAllocs()
			for b.Loop() {
				var head locus.Version
				for range versions {
					head, err = s.Replace(id, next)
					if err != nil {
						b.Fatal(err)
					}
					current, next = next, current
				}
				if head != through+versions {
					b.Fatalf("published through %d, want %d", head, through+versions)
				}
				start := time.Now()
				for through < head {
					through += locus.Version(budget)
					want := iox.ErrMore
					if through == head {
						want = iox.ErrWouldBlock
					}
					batch, err := w.Read(row[:], budget)
					if batch != (locus.Batch{Through: through}) || err != want {
						b.Fatalf("read at %d returned %+v, %v", through, batch, err)
					}
				}
				drain += time.Since(start)
			}
			b.ReportMetric(float64(drain.Nanoseconds())/float64(b.N), "ns/drain")
			if err := w.Cancel(); err != nil {
				b.Fatal(err)
			}
		})
	}
}
