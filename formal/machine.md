# How the index works

A space keeps its versions in four spatial frames. Each published frame contains the entities and their search tree, the subscriptions, and the change that produced that version. Writers prepare a new frame in private. Readers can keep using an older frame until they release it.

Entity slots give entities stable IDs. A separate array orders live slots by the Morton key of each shape’s center, breaking ties by slot number. The key interleaves 30 bits per axis in 2D or the high 20 bits per axis in 3D. Search uses the full extent of the shape, including any part of a ball that extends beyond the allowed range for its center. Even when two centers have the same key, a search can distinguish their shapes.

Each leaf stores the bounding box of one shape. Unused leaves are empty. Each branch stores the union of its children’s boxes. When a writer changes an entity, it moves the affected entries and leaf boxes together, then recomputes just their ancestors.

A snapshot query and a watch’s initial enumeration use the same traversal. At each branch they test the query shape against the node’s box. For a disk or sphere, the nearest point in the box determines whether to descend. A branch that misses costs one visit. At an occupied leaf, the reader tests the entity’s shape itself. Both tests include tangency.

## Publication

The atomic head identifies the current frame by a two-bit index and a strictly increasing 47-bit version. Versions start at one. A marker bit identifies a closing version on the same frame. The high bit seals the space. A free frame has tag zero. A writer reserves it with the recipient of the change. The published tag adds the version above that recipient.

A writer claims a writer slot, protects the current head and copies its frame into a reusable frame. It edits that copy, then uses one compare-and-swap (CAS) on the head to publish the new version. At that instant the geometry, index and subscription records become visible together. If another writer changed the head first, an ordinary update returns its candidate frame and retries. A close changes the head token on the existing frame.

When a writer or snapshot validates a head that published a new frame, it marks the frame with that version. Closing preserves that tag. This changes only the atomic state word. Every writer therefore marks its starting frame before publishing a successor. A publisher can pause immediately after its CAS because the next writer takes care of marking the frame before replacing it.

## Protection

To read the current frame, a writer or snapshot first loads the head, stores that token in its own protection slot, then loads the head again. If both loads match, it can read the frame. Otherwise it retries. It keeps the token in its slot until it finishes reading. The head and these protection words use sequentially consistent atomic operations. Versions never repeat.

A writer looking for storage protects its starting version before scanning. It can reuse a free frame or look for a committed frame older than its starting version at a different address. A reader that validated the candidate must already have announced its address and a version at least as recent as its payload. That includes a closing version that shares the frame. An older announcement belongs to a previous occupant and can be skipped. After checking readers and subscriptions, the writer claims the frame with a CAS on the complete tag it observed. If another writer has already reclaimed the committed frame, that comparison fails.

## History

Before publishing a subscription, its owner records the proposed starting version. `Initial` reads that frame using the address saved by `Watch`. After initial enumeration, the next version to check is `Batch.Through+1`. An entity writer records which open regions intersect the new shape and where membership changed. The frame also supplies the memberships at the previous shape. A writer can reuse either endpoint of that move, even for a different entity or a move in the opposite direction. A watch that starts or changes region invalidates those saved memberships. After one or more closes the next writer restricts both endpoints to the watches that remain open.

A reclaimer checks the unread intervals of just the watches that changed. For a watch activation it checks the owner. A region move whose whole walk is one empty visit has no historical recipient. Every other region move names its owner. If the candidate falls within the sampled bounds, the reclaimer checks that the slot still holds the generation recorded in its protected frame. A replacement subscription starts after the writer’s protected version.

`Read` samples the head once. With a one-visit budget, it searches for the next unread version's tag if that version is older than the sampled head. On a match, it reads the crossing bit and checks that the tag still names the same version. With a larger budget and older versions still to read, it samples the crossing bit and then the tag at each of the four addresses before advancing. A frame the watch still needs stays at its address until the watch finishes that version. Between those frames the reader can charge quiet versions together, up to the remaining budget, the individual closing version or the sampled head.

The sampled head may still carry its writer’s reservation. For a reservation addressed to this watch, the reader checks whether the same head is current. If a successor has published, it checks the tag again for the original version.

For an entity update, a watch whose membership changed reads the direction and the entity ID from its retained frame. Every other watch charges one empty visit. On a region move the writer checks the root of the same entity tree against the old and new regions. If the root finishes silently, every watch can charge one empty visit from the version alone. For a changed root leaf the frame records the direction. For an open branch the reader charges the root visit and resumes at its first child. When both regions are boxes, a subtree can be skipped if clipping either region to its extent gives the same result. If either region is a ball, the reader can skip a branch when both regions contain its entire extent or both miss it. For each remaining occupied leaf, it tests the entity against both regions. If the call stops partway through a version, the subscription keeps that frame.

An individual close names its watch and proposed version in one atomic word. Other closers can publish that watch’s marker on the current frame. If an entity edit wins the same version, the watch stays open. After the marker wins, the publisher or the next caller to protect that head records the cut in the watch slot. Every successor therefore sees the cut before it can publish. A paused closer can still hold its starting frame and writer slot. The space closes all remaining watches by setting the seal bit on one new marker. A closed subscription keeps its earlier cut. Its owner can finish reading or cancel the unread suffix.

## Progress

A writer that keeps taking steps can finish an update on a stable head when the required storage and writer slot are available. A failed publication CAS means another writer published first. Each writer does finite work to prepare a frame. Other writers can publish without finishing a paused writer’s private work. This gives system-wide lock-free progress under the stated storage and native atomic assumptions. One writer can still retry indefinitely. A finite scan can return `iox.ErrWouldBlock` when it cannot claim storage, including when a paused subscription retains every otherwise reusable frame.

Live entities occupy consecutive leaves. A query, activation or region move starts at the smallest complete subtree that holds them. An empty frame uses one empty leaf. Each visit checks one node. To skip a branch or finish a leaf, the cursor adds one to its index and shifts out the trailing zero bits. It stops when the result leaves the chosen subtree. Both descent and skipping take constant work. With a positive budget of B visits, `Next` and `Initial` take O(B) work. `Read` has the same worst-case bound. It scans the four addresses at most once per call for older versions. It checks the sampled head separately if it reaches that version. [Time and space bounds](refine.md#resource-and-progress-bounds) · [Proofs and assumptions](claims.md)
