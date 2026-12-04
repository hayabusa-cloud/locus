# locus

Locus indexes shapes and reports when entities enter or leave a region. Callers drive each operation, supply buffers and handle clocks, networking and application policy. Keep runtime operations allocation-free and keep background workers and callbacks out of the core.

- Boundary contact counts as an intersection. Each successful `Insert` returns a new ID, even when it reuses a slot.
- Keep a snapshot until all reads using it finish. Give each cursor and subscription a single owner. Finish `Initial` before calling `Read`, and process `dst[:batch.Count]` before handling the error. `Batch.Through` reports the last version the subscription has finished checking.
- Keep publication and reader protection sequentially consistent. With a writer slot available, a space or subscription can close even when readers hold all four frames. Before changing public behavior, check the [API contract](spec.md). For changes to publication or frame reuse, use the [algorithm guide](formal/machine.md) and the [comparison with Go](formal/refine.md).
- Run `bash verify.sh` with Go 1.27+ and the Lean version in `proofs/lean-toolchain`. See the [benchmark guide](bench.md) and [proof guide](proofs/README.md).
