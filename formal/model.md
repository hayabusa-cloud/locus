# Geometry and region membership

At a committed version, the members of a region are the live entity IDs whose shapes share at least one point with it. A snapshot query returns these IDs with their shapes at that version. A subscription enumerates the same relation at activation, then follows changes to the set of IDs as either the entities or its region move. A shape replacement can preserve membership.

For a subscription that stays open across a commit, each newly matching ID produces one `Enter` and each ID that stops matching produces one `Exit`. Applying these changes to the starting membership reconstructs the set at every completed version before closure. A read can return part of a version. Even an empty event group needs a completed check before the version advances. Closing reports the end version and produces no exits. [Membership changes](../proofs/Locus/Delivery.lean) · [Rows returned through each version](../proofs/Locus/Receipt.lean)

All shapes include their boundaries. A point is a ball of radius zero. Rectangles and boxes have ordered endpoints on each axis.

A singleton box and a ball of radius zero at its center give the same shape value. In 2D and 3D, equality of two shapes in the same dimension means they describe the same closed region. This also holds for balls that extend past the coordinate limit. [Shape equality](../proofs/Locus/Equality.lean)

Two balls intersect when the squared distance between their centers is at most the square of the sum of their radii. For a ball and a box, find the nearest point in the box by clamping each coordinate of the center to the box’s endpoints. Compare its squared distance from the center with the squared radius. Two boxes intersect when their closed intervals overlap on every axis.

Let B = 2²⁹ − 1, the largest allowed coordinate magnitude or radius. Go converts coordinates to 64-bit integers before subtracting them. For two input shapes each difference has magnitude at most 2B, so the sum of three squared differences is at most 12B² < 2⁶³. Bounding-box endpoints fit in signed 32-bit integers because their magnitude is at most 2B. The same ball–box predicate accepts these wider node bounds during search. [Arithmetic bounds](../proofs/Locus/Geometry.lean) · [Node extents](../proofs/Locus/Enclosure.lean)

When a region moves, the reader also uses an integer square root to find which positions it covers on an axis-aligned segment. [Region changes](refine.md)

The rectangle or box with endpoints −B and B on each axis intersects every legal shape. Every legal box lies inside it, and every legal ball has its center in it. Querying this region enumerates the population at a snapshot. A watch on the same fixed region tracks the population across commits. [Coordinate-box proof](../proofs/Locus/Profile.lean)

An entity update changes one entity, and a region move changes one subscription. A watch compares membership before and after that change. Because each live ID occurs once in the index, it produces at most one transition for that ID at a given version. [Live entity index](../proofs/Locus/Census.lean) · [Region transitions](../proofs/Locus/Spatial.lean)
