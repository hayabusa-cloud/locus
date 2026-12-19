# locus

Use `code.hybscloud.com/locus` on 64-bit Linux with Go 1.27 or later to query shapes in 2D or 3D and track which entities enter or leave a region. Choose one unit for coordinates and radii. Touching counts as an intersection.

- [Query one version](agents/query.md) with `Snapshot`. Keep it until every lookup and cursor read finishes. Each cursor has one consumer.
- [Follow a region](agents/watch.md) with `Watch`. Give the subscription and all its copies one owner. Finish `Initial` before `Read`. Use `Batch.Through` to decide which versions are complete.
- [Manage capacity](agents/capacity.md) by sizing the space and releasing handles. Process each returned prefix before checking the error. A write that returns `iox.ErrWouldBlock` published nothing.

Run `go test -timeout=120s -run '^Example' -v .` from the module root for the [query and subscription examples](example_test.go). The [watch program](examples/watch/main.go) follows one point through a move and shutdown.

## Contributors

Preserve the [API contract](spec.md), allocation-free runtime operations and caller control of scheduling. Keep background workers and callbacks out of the core. For publication and frame reuse, preserve sequential consistency and check the [algorithm](formal/machine.md) against the [Go implementation](formal/refine.md). Run `bash verify.sh` with the [pinned Lean toolchain](proofs/lean-toolchain). [Proofs](proofs/README.md) · [Benchmarks](bench.md)
