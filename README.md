# locus

[![Go Reference](https://pkg.go.dev/badge/code.hybscloud.com/locus.svg)](https://pkg.go.dev/code.hybscloud.com/locus)
[![Coverage](https://codecov.io/gh/hayabusa-cloud/locus/branch/main/graph/badge.svg)](https://codecov.io/gh/hayabusa-cloud/locus)
[![License](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)
[![Benchmarks](https://github.com/hayabusa-cloud/locus/actions/workflows/benchmarks.yml/badge.svg)](https://github.com/hayabusa-cloud/locus/actions/workflows/benchmarks.yml)

[English](README.md) | [简体中文](README.zh-CN.md) | [Español](README.es.md) | [日本語](README.ja.md) | [Français](README.fr.md)

Lock-free spatial indexing and region events for Go.

## Overview

Package locus is a Go library for querying a 2D or 3D space and tracking which entities enter or leave a region. Each entity has an ID and a shape. The entity belongs to a region if its shape and the region share a point.

A snapshot lets you run several queries against one version while other goroutines update the space. Between two snapshots, an entity can enter a region in one update and leave in the next.

To see both changes, start a subscription with `Watch`. It records the starting version and begins tracking changes in one atomic operation. You can read the initial list in batches, then read each subsequent `Enter` and `Exit`, including any that occurred while you were reading the list.

## Installation

```sh
go get code.hybscloud.com/locus
```

Package locus requires Go 1.27 or later on 64-bit Linux. It uses `iox` to signal when to continue or retry and `spin` to space out retries when writers compete. Your application drives the operations and handles timing, networking and policy.

## Shapes and regions

Use points, disks and rectangles in 2D, or points, balls and boxes in 3D. Choose a common unit for coordinates and radii. The constructors accept integer coordinates from `-locus.Limit` to `locus.Limit` and integer radii from zero to `locus.Limit`.

A point on the edge of a disk counts as a match. You can test two shapes directly with `Intersects`.

```go
disk, err := locus.Circle(0, 0, 10)
if err != nil {
	panic(err)
}
for _, x := range []int32{10, 11} {
	p, err := locus.Point(x, 0)
	if err != nil {
		panic(err)
	}
	fmt.Println(x, disk.Intersects(p))
}
// 10 true
// 11 false
```

## Working with a space

Pass the dimension and capacities to `locus.New`. Reserve at least one slot each for entities, snapshots and writers. Set `Config.Subscriptions` to the number of watches you need, or leave it at zero if you only need updates and snapshot queries.

| API | What it does |
|---------|----------------|
| `New`, `Config`, `Bytes` | Create a space and inspect its capacities and reserved memory |
| `Point`, `Point3`, `Circle`, `Sphere`, `Rect`, `Box` | Construct a shape |
| `Shape.Bounds` | Read the minimum and maximum coordinates on each axis |
| `Insert`, `Replace`, `Remove` | Add, update or remove one entity |
| `Snapshot`, `Lookup`, `Query`, `Next`, `Release` | Read one retained version |
| `Watch`, `Initial`, `Region`, `Read` | List initial members, move the region and read changes |
| Subscription `Close`, `Cancel` | Stop at a version and finish reading, or discard unread changes |
| Space `Close`, `Settled` | Close the space and check whether handles and writer slots have been released |

`Replace` preserves the entity’s ID. After `Remove`, inserting another entity gives it a new ID even if it occupies the same position.

### A point leaving a disk

The [watch example](examples/watch/main.go) inserts the point at `(10, 0)`, starts a watch on the disk and takes a snapshot. It moves the point to `(11, 0)` before reading either result.

```sh
GOWORK=off go run code.hybscloud.com/locus/examples/watch
```

```text
moved outside at version 4
initial members at version 3: 1
snapshot matches at version 3: 1
Exit at version 4
closed at version 5, read through 4
settled: true
```

Both `Initial` and the snapshot query still find the point at version 3. `Read` delivers the `Exit` from version 4 even though the caller has already closed the watch. Closing at version 5 produces no extra exits.

### Reading in batches

Give `Next`, `Initial` and `Read` a nonempty buffer and a positive visit budget. The buffer limits how many results fit. The budget limits how much of the index or history the call examines. A visit can produce no result.

For a snapshot query, process `dst[:n]` after each `Next`. In the [occupancy example](example_test.go), the first call visits the root of the search tree and returns `(0, iox.ErrMore)`. The next call finds a match and still returns `iox.ErrMore`. If you only need to know whether the region is occupied, you can stop there. Keep the snapshot until its last reader finishes, then call `Release`.

Give each cursor and each subscription one owner. For a subscription, collect `dst[:n]` from each `Initial` call through the final `nil` before calling `Read`. Then process `dst[:batch.Count]` before checking the error from `Read`. All three outcomes below can accompany changes.

| Result | Next step |
|---|---|
| `iox.ErrMore` | Resume the same operation, even if it returned zero results. |
| `iox.ErrWouldBlock` | `Read` caught up to the version it saw at the start of the call. Read again after further updates. |
| `nil` | `Next` or `Initial` has finished. For `Read`, the subscription has reached `Batch.Closed` and released its slot. |

### One version across two reads

A watch reports changes in membership. A point that moves within the region produces no event. A single call to `Region` can bring several points into the region at once.

In the [two-point example](example_test.go), the region expands at version 5 to include both points. The caller provides space for one change per read.

| `Read` call | Event | `Change.Version` | `Batch.Through` | Result |
|---|---|---|---|---|
| 1 | `Enter` | 5 | 4 | `iox.ErrMore` |
| 2 | `Enter` | 5 | 5 | `iox.ErrWouldBlock` |

`Batch.Through` is the last version the watch has finished checking. Both points entered together, so wait for `Through` to reach 5 before reporting the new membership. A version with no events can also advance `Through`.

To keep pending events, call `Close`, finish `Initial` and call `Read` until it returns `nil`. On the final read, `Batch.Through` is the version just before `Batch.Closed`. To discard unread events, call `Cancel`. [API contract](spec.md)

## Storage and progress

`New` reserves space for four copies of the spatial index, called frames, and for the configured handle slots. Runtime operations reuse this storage. Package locus uses Morton keys to sort shapes by their centers. Each subtree has a bounding box, so a query can skip whole branches. In the worst case it visits every entity.

For a spatial update, a writer copies the current frame, applies the change and publishes the new frame with one sequentially consistent compare-and-swap. Copy time scales with the configured entity and subscription capacities. Reusing a frame can require checking which frames writers, snapshots and subscriptions still need. [Algorithm](formal/machine.md) · [Time and space bounds](formal/refine.md#resource-and-progress-bounds)

Updates and snapshot acquisition are lock-free across the system when storage and writer slots are available, atomic operations make progress and callers respect handle lifetimes. An individual caller may retry indefinitely.

A paused subscription can hold enough history to prevent another update. If a write returns `iox.ErrWouldBlock`, it published no version. Advancing a watch or releasing a snapshot can free a frame. With a writer slot available, the space or a watch can still close using the current frame.

## Testing

Run the Go checks from the root of the locus repository. They compare geometry and event histories against independent implementations, explore a small set of concurrent operations in all modeled orders, run the race detector and check allocations on first and repeated use.

```sh
bash verify.sh go
```

See the [benchmark guide](bench.md) to measure throughput and latency.

## License

[MIT](LICENSE). ©2026 [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com)
