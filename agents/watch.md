# Which version can I publish?

Start with `space.Watch(region)`. It fixes the starting membership and begins tracking later changes in one operation. Build the initial set from the IDs returned by `Initial` through its final `nil`. That set belongs to `watch.Version()`, even if the region moved in the meantime.

For each `Read`, consume `dst[:batch.Count]` before reusing the buffer. Group changes by `Change.Version`. Apply `Enter` and `Exit` through `batch.Through` in version order. Keep any later changes for the next call. A version can finish without producing an event.

In the [two-point example](../example_test.go), expanding the region at version 5 produces two entries. After one entry, `Through` is still 4. Publishing now would show one member, even though the set went directly from zero to two.

- On `iox.ErrMore`, resume the same watch, even after zero changes.
- On `iox.ErrWouldBlock`, the watch has caught up to the version sampled by this call. Read again when your application expects more work.
- To keep pending changes, call `Close`, finish `Initial` and read until `nil`. This final call releases the slot and can still return changes. To discard unread results, call `Cancel`.

For [several watches](../spec.md#combining-region-results), choose a version in the same space at which all were open. Wait until each has checked through it and apply only changes up to that version.
