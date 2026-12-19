# Spatial contract

A `Space` has two or three dimensions. Callers choose one unit for all integer coordinates and radii in the space. Shape constructors accept coordinates from `-Limit` to `Limit`, where `Limit = 2^29 − 1`. Radii range from zero to `Limit`. A box’s lower endpoint can equal its upper endpoint on any axis. Shapes include their interiors and boundaries in continuous Euclidean space. A ball with radius zero is a point, and shapes that just touch intersect. Callers handle projections, simulation, networking, policy and clocks. [Geometry and membership](formal/model.md)

`Shape.Bounds` returns the lower and upper corners of the smallest axis-aligned box containing the whole shape. Each corner is a `[3]int32` in x, y, z order. Both z coordinates are zero in 2D. A disk centered at `(Limit, 0)` with radius 1 has an upper x coordinate of `Limit + 1`. The zero-value `Shape` returns two zero arrays.

`New` allocates four spatial frames and storage for the configured entities, subscriptions, snapshots and writers. Runtime operations use this fixed storage. A mutation that returns `iox.ErrWouldBlock` has published no version. If `Watch` claimed a subscription slot before it ran out of frames, releasing the slot consumes that generation. A reader finishing a version or a caller releasing a handle can make space available. Publication and reader protection use sequentially consistent 64-bit atomics. Package locus supports Go 1.27 or later on 64-bit Linux.

## Updates and identity

`Insert`, `Replace` and `Remove` each update one entity atomically. `Subscription.Region` updates one region atomically. Each published change gets its own version, so a subscription can observe an entity entering on one call and leaving on the next. Once a writer acquires a slot and observes a live entity or an open subscription, replacing its shape or region with an equal value returns that version. This requires no spare frame.

Two valid `Shape` values in the same dimension compare equal with `==` exactly when they describe the same closed region. For example, a point, a circle of radius zero at that point and a rectangle with both endpoints at that point all compare equal. The same rule applies in 3D.

An entity ID belongs to one space and one insertion. Removing an entity retires its ID. Reusing the slot gives the new entity a different ID. An update that checks a missing or retired ID returns `ErrStale`. IDs can be compared and kept after the space is gone without keeping its storage alive.

The current state, retained states and writers’ private candidates share four frames. A change that needs another frame returns `iox.ErrWouldBlock` when all four are occupied. Closing a subscription or the space advances the version on the current frame. Versions start at one and increase with every publication. Package locus reserves enough version numbers to close every subscription and the space. Version and handle generation counters never wrap. Exhaustion returns `ErrExhausted`. Compare versions only within the same space.

## Snapshots

`Snapshot` retains a version that was current during the call. `Lookup` and `Query` read that version even if a writer later removes or replaces an entity. `Next` copies each matching entity’s ID and shape into the caller’s buffer. Each match appears once, in unspecified order. Give it a nonempty buffer and a positive visit budget. It returns `nil` when the search finishes.

To check whether a region is occupied, give `Next` room for one entity. The first match answers yes, even with `iox.ErrMore`, and you may discard that cursor. Zero matches with `iox.ErrMore` leave the question open. The region is empty at this snapshot if the search finishes without ever returning a match.

Keep the snapshot until all lookups and cursor reads using it finish. Copies share the same handle. Releasing any copy releases it for all copies, and repeated release is harmless. Each cursor has one consumer. Snapshots and cursors can move between goroutines with ordinary synchronization.

## Subscriptions

Set `Config.Subscriptions` to at least one when creating a space that will use `Watch`. A space with zero subscription slots supports entity updates and snapshot queries. While that space is open, calling `Watch` with a valid region returns `iox.ErrWouldBlock` on every attempt. When existing subscriptions occupy the slots, draining a closed subscription or canceling one can free a slot for a retry.

`Watch` records a starting version and begins tracking later changes in the same atomic operation. `Initial` lists the entities intersecting the original region at that version, even if the region or the entities move while the caller reads. Finish `Initial` before calling `Read`. A valid `Watch` on a closed space returns `ErrClosed`, even when all subscription slots are occupied.

After `Initial`, an entity that starts intersecting the region produces exactly one `Enter`. An entity that stops intersecting it produces exactly one `Exit`. Moving the region can change membership for many entities at one version. An entity that continues to intersect produces neither event. The initial list is separate from these events. A batch can contain changes from several versions. Each change keeps its own version, and earlier versions come first. The order within a version is unspecified.

Give `Read` a positive visit budget and a nonempty buffer. It reads up to the version it samples at the start of the call. Always process `dst[:batch.Count]` before handling its error. `Batch.Through` is the last version the subscription has finished checking, including versions with no events. Starting with the initial members and applying all events up to and including `Through` gives the members at that version. For example, if a read returns the first of two changes at version 12, `Through` stays at 11. Even after the last change, the reader may need more visits to finish checking that version.

| Result from `Read` | Meaning |
|---|---|
| `iox.ErrMore` | The budget or buffer ran out with at least one visit still due through the sampled version. One visit and one output slot suffice to resume. |
| `iox.ErrWouldBlock` | The call caught up to that version. This also applies when the last change filled the buffer or used the last visit. |
| `nil` | The subscription reached its closing version and released its slot. `Batch.Closed` gives that version and `Batch.Through` gives the preceding version. The same call can use its last visit or fill the buffer. |

`Close` sets an end version. The caller can still read the initial members and every change after the starting version and before the end version. Closing produces no extra exits. To free the subscription slot, finish `Initial` and call `Read` until it returns `nil`, or call `Cancel` to close and discard unread results. All methods on a subscription, including `Region`, `Close` and `Cancel`, require one owner. Copies of a released handle cannot operate on a subscription that later takes its slot.

## Combining region results

Use one snapshot for queries that contribute to the same answer. With a fresh snapshot per query, a single point moving from A to B can make two disjoint regions appear occupied at once.

| Question | How to answer it on one snapshot |
|---|---|
| Are A and B each occupied? | Find one match in each region. The matches may have different IDs. |
| Which entities touch both regions? | Take the IDs common to both results. An entity can touch A and B at different points. |
| Which entities touch the overlap of two rectangles or boxes? | Intersect the bounds and query the resulting rectangle or box. An empty overlap has no matches. |
| Which entities touch A and miss B? | Remove B’s IDs from A’s results. |

For watches, finish each `Initial` and compare memberships at a version when all watches were open in the same space. Apply each watch’s changes through that version once its `Batch.Through` reaches it. Keep later rows for later versions.

If a game reports visibility once per tick, take one snapshot after the tick’s last update and before the next tick’s first update. Query each viewer’s final region on that snapshot and compare the resulting IDs with its previous set. A persistent watch can produce the same result by applying its changes through the tick’s final version. Moving an entity and a viewer’s region in separate calls can produce an entry and an exit even when their relative position stays fixed. Detecting contact along the path between two positions requires the game’s motion model.

A rule that accepts entities missing every queried region also needs a way to find those entities. A `Rect` or `Box` spanning `-Limit` to `Limit` on every axis finds every live ID. Even a ball extending beyond a face has its center inside. Watching that shape reports each subsequent insertion and removal while the watch is open.

## Closure and resources

`Space.Close` stops new snapshots, subscriptions and entity updates. It closes every still-open subscription at the same version. A subscription that closed earlier keeps its own end version. While its handle is live, repeated `Close` returns that version, a valid `Region` returns `ErrClosed`, and `Cancel` can release it even when every writer slot is busy. After the space closes, valid entity mutations and region replacements also return `ErrClosed` when all writer slots are busy. Existing snapshots remain readable, and existing subscriptions can finish reading or cancel.

Finishing `Initial` releases the subscription’s hold on its starting frame. A subscription retains an entity update when it produces an `Enter` or `Exit`. It retains its own region move when the first visit returns a change or leaves more nodes to check. A move that finishes in one empty visit can release its frame before the owner reads it. For example, comparing two spheres at both integer heights of a one-unit-thick 3D subtree can establish that every entity in it keeps its membership. An entity staying inside or outside costs one empty visit, as does another subscription starting, moving or closing. Those visits still advance `Batch.Through` after the frame has been reused.

Suppose the watches are paused in an otherwise idle, open space with no snapshots and enough version numbers. To replace a live entity with a different shape, count the distinct frames that watches still need besides the current frame. With at most two, the writer has a destination. Three block the write, even if it would produce no events. The same rule applies when a watch moves to a different region.

Several watches waiting for the same crossing share one frame. Canceling one frees its subscription slot. The frame stays held while any other watch still needs it. A snapshot can independently retain any frame. A stopped writer can occupy a writer slot and hold its starting frame and one candidate. A writer can reuse a frame even if a paused caller still names a previous occupant of that address. With an available writer slot, a subscription or the space can still close while all four frames are held. Reusing frames requires no background worker or allocation.

Once a subscription publishes its close, later entity moves can reuse frames even if the closing caller pauses. The subscription still holds any frames it needs to finish reading earlier changes.

The caller coordinates shutdown. Stop submitting new work and close the space. Drain or cancel subscriptions, and release snapshots after their readers finish. `Settled` checks that the space is closed and that each snapshot, subscription and writer slot was free when sampled. A call can release its slot before it returns. Wait for outstanding calls to return before discarding the space.

Updates and snapshot acquisition are lock-free across the system when storage and writer slots are available and native atomic operations make progress. Individual callers can retry indefinitely. A capacity error does not count as a successful update. A cursor call does a bounded amount of work for its visit budget and configured capacities. These bounds count operations. The Go scheduler and garbage collector can affect elapsed time.

Reserving more entity slots adds no visits to a snapshot query, initial enumeration or region move over the same ordered entities and shapes. A frame with zero or one entity takes one visit for any of these walks. [Traversal bounds](formal/refine.md#resource-and-progress-bounds)
