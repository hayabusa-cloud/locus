# Geometry and region membership

A committed version records the shape of each live entity and the region of each open subscription. All shapes include their boundaries. A point is a ball of radius zero. Rectangles and boxes have ordered endpoints on each axis.

Two balls intersect when the squared distance between their centers is at most the square of the sum of their radii. For a ball and a box, find the nearest point in the box by clamping each coordinate of the center to the box’s endpoints. Compare its squared distance from the center with the squared radius. Two boxes intersect when their closed intervals overlap on every axis.

Let B = 2²⁹ − 1, the largest allowed coordinate magnitude or radius. Go converts coordinates to 64-bit integers before subtracting them. Each difference has magnitude at most 2B, so the sum of three squared differences is at most 12B² < 2⁶³. Bounding-box endpoints fit in signed 32-bit integers because their magnitude is at most 2B. Pairwise intersection uses only integer comparisons, addition and squared distances. [Arithmetic bounds](../proofs/Locus/Geometry.lean)

For a subscription that stays open across a commit, compare the matching entity IDs immediately before and after the commit. Each newly matching ID produces one `Enter`. Each ID that stops matching produces one `Exit`. Applying those changes to the previous membership gives the new membership. Repeating this from the starting version gives the membership at every version the caller has finished reading. Closing a subscription reports its end version without generating `Exit` events for entities still in the region.

The same rule can be expressed by counting matches. For a fixed intersecting pair of shapes, let e and q be the counts of the corresponding entity and region records, and let de and dq be their signed changes. The change in the number of matching pairs is `(e + de)·(q + dq) − e·q = de·q + e·dq + de·dq`. A Locus commit changes at most one side. Each live entity occurs once in the index, so a subscription reports at most one transition for that entity per commit. [Membership and counting proofs](../proofs/Locus/Relation.lean)

Each version after activation and before closure has an event group, even if no entity enters or exits. A read can return part of a group. The completed version advances once the reader finishes checking that group, including any work after the last event. [Version groups](../proofs/Locus/Observation.lean)
