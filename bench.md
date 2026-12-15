# Measurements

Use Go 1.27 or later on 64-bit Linux. `New` allocates the space’s storage. Measure construction separately from later operations. The allocation tests cover both the first call and repeated calls.

```sh
export GOWORK=off
go test -timeout 120s -race ./...
go test -timeout 120s -run '^$' -bench . -benchmem -benchtime=200ms -count=10 .
go run ./tools/bench -dimensions 3 -entities 256 -writers 4 -n 100000
go run ./tools/bench -dimensions 2 -entities 4096 -writers 8 -rate 10000 -n 100000
```

| Benchmark | What it measures |
|-----------|------------------|
| `BenchmarkQuery` | An indexed query and a direct scan over the same entities at the same version. The index reports node visits per query. |
| `BenchmarkQuerySparse` | Queries matching all live entities in a space with 1,024 reserved slots, with one or five entities present. |
| `BenchmarkQueryExtent` | Queries against 256 points in 2D or 3D. The cases cover a cluster in a ball’s bounding-box corner, two regions containing every point, and a disjoint point query. Visit counts come from a separate one-visit traversal outside the timed loop. |
| `BenchmarkReplace` | Updating one live entity. |
| `BenchmarkInsertBlocked` | Retrying an insert with every entity slot occupied, or with one vacant slot and three snapshots holding the historical frames. Both cases run at capacities 64 and 2,048. |
| `BenchmarkReplacePopulated` | Updating one of 256 entities when it keeps its position in Morton order or moves from one end to the other. |
| `BenchmarkReplaceAfterCancel` | Moving one point among three positions with 1,024 subscription slots and no active watches. Compare an unused space with one where all 1,024 watches were canceled before insertion. |
| `BenchmarkObserve` | Updating an entity and reading the resulting change. |
| `BenchmarkReadQuiet` | Resuming a watch after 4,096 updates outside its region with visit budgets of 1, 32 and 4,096. `ns/op` includes the updates and the reads. `ns/drain` times the reads and their checks from the first call through the last completed version, with one clock measurement per drain. |
| `BenchmarkRegion` | Moving a region over 256 points in 2D and 3D. The box cases keep all memberships or change 31. The ball cases enclose all points or change 63. Each checks the event count and `Batch.Through` and reports reads per move with a budget of 32 visits. |

The command in `tools/bench` uses the space’s four frames. It reports successful updates, attempts, calls that returned `iox.ErrWouldBlock`, changes read, reserved bytes and throughput. It reports p50, p99 and p99.9 latency in nanoseconds.

The report labels the reader policy as `ReadBackoff: "idle"`. The reader backs off only when it catches up without receiving rows or advancing `Batch.Through`. Every other read resets the wait. Compare runs with the same reader policy because yielding can change both writer contention and the time until the next read.

`PublicationNS` measures the time until the writer returns. `CompletePrefixNS` measures the time until a read first reports `Batch.Through` at or beyond the update’s version. The subscription can observe a publication before the writer returns. By default, timing starts when the caller issues the request. With `-rate`, timing starts at its scheduled arrival and includes any delay before execution and any retries. Timing begins after construction and initial population and includes every measured request, with no warmup discarded.

For comparisons, record the CPU topology, kernel, toolchain, `GOMAXPROCS`, source revision, workload, capacities and offered rate. Use an external profiler or `/usr/bin/time` for CPU and resident memory. Run at least ten independent samples and report the uncertainty in the measured percentiles, especially p99.9. A benchmark average cannot give a latency percentile.

Vary dimensions, entity count, shape size, query radius, writer contention and how long readers hold versions. A snapshot holds one frame. A paused subscription can hold all pending frames through its closing version or the current head. Report successful updates separately from calls that could not claim storage. Copying a frame scales with entity and subscription capacity. Updating the bounding boxes depends on how far the entity moves in Morton order and the height of the tree. Reuse depends on how many slots a writer must check, and query cost depends on how much the shapes overlap. [Time and space bounds](formal/refine.md#resource-and-progress-bounds)
