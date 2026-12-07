# locus

[![Go Reference](https://pkg.go.dev/badge/code.hybscloud.com/locus.svg)](https://pkg.go.dev/code.hybscloud.com/locus)
[![Coverage](https://codecov.io/gh/hayabusa-cloud/locus/branch/main/graph/badge.svg)](https://codecov.io/gh/hayabusa-cloud/locus)
[![License](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)
[![Benchmarks](https://github.com/hayabusa-cloud/locus/actions/workflows/benchmarks.yml/badge.svg)](https://github.com/hayabusa-cloud/locus/actions/workflows/benchmarks.yml)

[English](README.md) | [简体中文](README.zh-CN.md) | [Español](README.es.md) | [日本語](README.ja.md) | [Français](README.fr.md)

Lock-free spatial indexing and region events for Go.

A Locus space indexes points, disks and rectangles in 2D, or points, balls and boxes in 3D. A snapshot lets you search one version while writers update the space. A subscription lists the entities that intersect a region when the subscription starts, then reports each `Enter` and `Exit`. Coordinates and radii use bounded integers. Touching a region’s boundary counts as an intersection.

## Installation

```sh
go get code.hybscloud.com/locus
```

Requires Go 1.27 or later on 64-bit Linux. Locus uses `iox` to report when to read or retry and `spin` to back off when writers compete. The caller drives all operations and handles timing, networking and application policy.

## Operations

Set `Config.Subscriptions` to at least one to use `Watch`. Leave it at zero if you only need entity updates and snapshot queries.

In the [watch example](examples/watch/main.go), a point on a disk’s boundary moves one unit outward. The earlier snapshot and the watch’s initial list both include the point. `Read` returns an `Exit` at the version of the move.

```sh
GOWORK=off go run code.hybscloud.com/locus/examples/watch
```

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

Keep a snapshot until every query using it has finished. Give each cursor and subscription one owner. Other goroutines can update entities at the same time. `Batch.Through` is the latest version the subscription has finished reading. To close a subscription and keep its pending events, call `Close`, finish `Initial`, then call `Read` until it returns `nil`. To discard unread events, call `Cancel`. Closing a subscription does not generate `Exit` events.

Process `dst[:batch.Count]` before checking the error from `Read`. `iox.ErrMore` means there is more work, even if the call returned no changes. `iox.ErrWouldBlock` means `Read` caught up to the version it saw at the start of the call. Either result, or the final `nil`, can accompany changes. `Next` and `Initial` also return `nil` when finished. A write can return `iox.ErrWouldBlock` if it runs out of capacity. Callers supply the buffers and decide when to retry. [API contract](spec.md)

## Construction

Locus orders entities by their Morton keys and stores a bounding box for each subtree. A writer copies the current frame, applies its change and publishes the whole frame with one sequentially consistent compare-and-swap. `New` allocates four spatial frames and the handle slots up front. Runtime operations use that storage. Copying a frame costs time proportional to the configured entity and subscription capacities. Reusing one can require checking which frames writers, snapshots and subscriptions still need. A query can visit every entity. [Algorithm](formal/machine.md) · [Time and space bounds](formal/refine.md#resource-and-progress-bounds)

Lock-free progress applies to the system as a whole. It assumes that storage and writer slots are available, atomic operations make progress, and callers respect handle lifetimes. An individual caller can retry indefinitely. A paused subscription can fill the history storage. At that point an update can return `iox.ErrWouldBlock` without publishing anything. Closing reuses the current frame.

## Testing

Run the Go checks from the Locus repository root. They compare geometry and event histories against independent implementations, explore a small set of concurrent operations in all modeled orders, run the race detector and check allocations on first and repeated use.

```sh
bash verify.sh go
```

See the [benchmark guide](bench.md) to measure throughput and latency.

## License

[MIT](LICENSE). ©2026 [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com)
