# Is the region occupied?

Take a snapshot and call `view.Query(region)`. To answer yes or no, pass a one-element buffer and a positive visit budget to `cursor.Next`. A visit can check a whole branch without returning an entity.

| Result | What you know |
|---|---|
| A match, with `nil` or `iox.ErrMore` | The region is occupied. You can stop here. |
| Zero matches and `iox.ErrMore` | Resume the same cursor. |
| Zero matches and `nil` | The search is complete. The region is empty if no earlier call found a match. |

For a complete list, consume `dst[:n]` on every call through the final `nil`. Each match appears once, in unspecified order. Use the same snapshot for [related queries](../spec.md#combining-region-results). A point moving from A to B between two snapshots can make both regions appear occupied.

Compare entities by ID. `Replace` preserves the ID. Removing an entity and inserting another gives the new entity a different ID, even at the same position. Call `Release` after the last reader finishes. All copies share that release.

In the [occupancy example](../example_test.go), both disks touch the origin. With one visit per call, the first call checks the root and the second finds a match.
