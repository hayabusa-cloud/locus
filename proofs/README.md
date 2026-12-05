# Proofs

This Lean project checks Locus’s spatial queries, subscription events and concurrent updates in a sequentially consistent model. It has no external Lean dependencies. Install the version named in `lean-toolchain` (Lean 4.35.0), then run the following commands from the repository root.

```sh
cd proofs
lake build
```

From the repository root, `bash verify.sh` runs the Go checks, builds the proofs and checks that each theorem named in the public claims exists in the built model. Use `bash verify.sh go` or `bash verify.sh lean` to run either part on its own. Set `LAKE` to use a specific `lake` executable. [Public claims](../formal/claims.md) · [Theorem reference check](Claims.lean)

[Locus.lean](Locus.lean) lists every proof module, and the default build checks them together. [Audit.lean](Audit.lean) checks that the required theorems exist and examines the axioms each theorem uses, including through other theorems. It permits only `propext`, `Classical.choice` and `Quot.sound`. A missing required theorem, a local axiom, an unfinished proof using `sorryAx`, or an axiom introduced by native evaluation fails the build.

## Where to read

| Question | Modules |
|----------|---------|
| Do distances, extents, versions and slot numbers fit in the implementation’s integer types? | [Geometry](Locus/Geometry.lean), [Refinement](Locus/Refinement.lean) |
| When do two constructor results describe the same region? Can a legal point distinguish different shapes? | [Shape equality](Locus/Equality.lean) |
| Can a query skip a subtree without missing a match? Do clipped boxes give the right answer when a region moves? | [Index](Locus/Index.lean), [Traversal](Locus/Traversal.lean), [Clip](Locus/Clip.lean) |
| When do two regions contain or miss a whole subtree? Can two balls intersect between grid points? | [Enclosure](Locus/Enclosure.lean), [Contact](Locus/Contact.lean) |
| Which entities can distinguish two regions inside the same extent? When can a segment or planar branch be skipped? | [Shapes](Locus/Shape.lean), [First contact](Locus/Profile.lean), [Segments](Locus/Slice.lean), [Squared grid distances](Locus/Disk.lean), [Planar sections](Locus/Plane.lean), [Distinct intervals](Locus/Intervals.lean), [Branch test](Locus/Rows.lean) |
| How do the word operations encode a center in Morton order? | [Morton](Locus/Morton.lean) |
| Does moving an entity in Morton order produce the same tree as rebuilding it? How many boxes change? | [Permutation](Locus/Permutation.lean), [Refit](Locus/Refit.lean) |
| When can a writer safely reuse a frame? What if a reader starts or stops during the scan? | [Protection](Locus/Protection.lean), [Retention](Locus/Retention.lean), [Scan](Locus/Scan.lean), [Lease](Locus/Lease.lean), [Demand](Locus/Demand.lean) |
| Which update becomes visible at a successful compare-and-swap? What happens to the old frame and active subscriptions? | [Store](Locus/Store.lean), [Machine](Locus/Machine.lean), [Lifecycle](Locus/Lifecycle.lean), [Publication](Locus/Publication.lean) |
| Do the initial entities and later events reconstruct membership at every completed version? | [Relation](Locus/Relation.lean), [Observation](Locus/Observation.lean), [Delivery](Locus/Delivery.lean), [Spatial](Locus/Spatial.lean), [Census](Locus/Census.lean), [Receipt](Locus/Receipt.lean) |
| How much storage can callers hold, and under what conditions do writers make progress? | [Resources](Locus/Resources.lean), [Capacity](Locus/Capacity.lean), [Progress](Locus/Progress.lean), [Protocol](Locus/Protocol.lean) |
| How much history can a paused subscription distinguish even when all entities return to their starting positions? | [Replay](Locus/Replay.lean) |
| Who owns each frame during preparation, retry and close? What can an insert do when a spare is available? | [Provision](Locus/Provision.lean), [Authority](Locus/Authority.lean), [Execution](Locus/Execution.lean), [Reserve](Locus/Reserve.lean), [Admission](Locus/Admission.lean) |
| How does a watch keep its original closing version when another caller publishes it? Why does an entity ID stay retired when its slot is reused? | [Registration](Locus/Registration.lean), [Closing](Locus/Closing.lean), [Identity](Locus/Identity.lean) |
| Does the tree walk emit every expected event in order? How many visits can a read take? | [Rows](Locus/Rows.lean), [Visits](Locus/Visits.lean), [Cursor](Locus/Cursor.lean), [Work](Locus/Work.lean) |
| How do snapshot protection, writer-slot release and the response seen by the caller fit together? | [Source](Locus/Source.lean) |
| How can one scan find every older frame a watch still needs and preserve the visit budget between them? | [Quiet history](Locus/Gap.lean) |

## What the checks cover

Four physical addresses serve material updates and snapshots across closing versions. A reader validates the version after sampling its crossing bit. Two bits per watch suffice to report an entity update and compute its next crossing from the new contact. The proof gives a matching lower bound for this information, using one fixed path of three points. [Frames](Locus/Frames.lean) · [Concurrent lookup](Locus/Audience.lean) · [Crossings](Locus/Crossing.lean)

The endpoint proofs give the work for an update that reuses either preceding shape. They also construct legal point and box populations that require every new bit of membership information, even with adaptive yes/no questions. [Endpoint reuse](Locus/Endpoints.lean)

For region moves the first visit determines whether the owner needs a historical frame. Two stationary points can produce different completion frontiers with identical memberships. The model gives the exact number of distinguishable histories for this family and checks which of them fit in four frames. [Region moves](Locus/Region.lean) · [Completion frontiers](Locus/Frontier.lean)

The executable reference machine gives each logical publication a frame. The representation guide relates the model to the scans in Go. [Operational binding](../formal/refine.md#operational-binding)

A modeled `Read` records its starting version limit, visit budget, available output space and returned rows. It can stop partway through a version, and other callers can act before it resumes. Once the subscription has finished that version, `executable_complete_rows` proves that its reads returned exactly the rows for that version. Starting with the members returned by `Initial`, `executable_prefix_membership` shows that applying the changes through successive completed versions recovers the membership at the last one. [Results and theorem index](../formal/claims.md)

The model also distinguishes publishing a version, releasing the writer slot and returning to the caller. Another writer may take the slot before the first caller sees its result. `Source.snapshot_payload` proves that a snapshot still refers to its original frame until the matching release. `executable_quiet_insert` identifies the conditions under which a completed insert must publish the requested shape. The Go branches, loops and atomics are matched to the model by source review. This comparison assumes the Go compiler and runtime, native atomic progress and correct use of handles. [Comparison with Go](../formal/refine.md)

The Go tests exercise the implementation separately. In particular, `go test -v ./internal/spec` explores all modeled schedules with three reusable frames, two writers making one and two updates respectively, and one reader. It finds a counterexample when a delayed publisher can mark a reused frame and checks the corrected algorithm over the same schedules. The explorer can pause an actor while others run. Its bounds limit what it can say about other schedules or unbounded progress. Other tests compare geometry and event histories with independent implementations, check for data races and measure allocations.
