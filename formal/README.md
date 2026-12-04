# Spatial model and implementation

The [API contract](../spec.md) describes what callers can observe through snapshots and subscriptions.

| Guide | What it explains |
|-------|------------------|
| [Geometry and membership](model.md) | When two shapes intersect and which changes produce an `Enter` or `Exit`. |
| [Algorithm](machine.md) | How a writer publishes a new version and how long readers can keep an older one. |
| [Proved properties](claims.md) | Which guarantees Lean checks and the assumptions each guarantee needs. |
| [Comparison with Go](refine.md) | Where to find the corresponding Go operations and how their time and storage costs depend on the configured capacities. |

The [proof guide](../proofs/README.md) gives the build command and identifies the Lean modules for each property.
