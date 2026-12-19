# What can make a retry succeed?

On `iox.ErrWouldBlock`, check which operation returned it. A mutation published no version. A subscription read may already have delivered changes.

| Operation | What to check |
|---|---|
| `Snapshot` | Release a snapshot after its last reader finishes. |
| `Watch` | With `Config.Subscriptions` set to zero, retries cannot succeed. To free an occupied slot, drain a closed watch or cancel it. |
| `Insert` | A full space needs a removal before another entity can fit. |
| Any mutation | A concurrent writer may still hold a writer slot. |
| `Insert`, `Replace`, `Remove`, `Watch`, `Region` | Advance slow watches and release unused snapshots so a writer can reuse a frame. |
| `Read` | Process the returned changes. The next call can see later versions. |

The [four frames](../spec.md#closure-and-resources) are shared. Several readers can hold the same frame. Releasing one reader may leave the others using it. A close needs no spare frame.

To shut down, stop submitting work and close the space. Drain or cancel subscriptions and release snapshots after their readers finish. `Settled` checks that the space is closed and the slots were free when sampled. Wait for outstanding calls to return before discarding the space.
