#set page(paper: "a4", margin: 20mm)
#set text(size: 10pt)
= Finite demand queue: from a filtering premise to an algorithm contract

The original `DemandPrefix.v` proves that a target-reaching concrete prefix is
retained when the control graph simulates concrete edges and `keep_relevant`
never rejects a relevant location. The latter was an explicit premise. This
development supplies that premise for the finite stamped FIFO queue algorithm;
it does not change execution, resource rules, target selection or loop cuts.

== Queue representation and actual native correspondence

`seen` means marked on enqueue, including both the already scanned tape prefix
and its outstanding suffix. `pending` is the outstanding suffix. Native
`Seed` marks a vertex with the current epoch and appends it once; `SeedAfter`
enumerates active outgoing edges; `FromPoint` advances a read index until a
target is found or the tape is exhausted. Logical adjacency already excludes
edges disabled by the chosen loop-cut mask. Multiple seeds use the same
deduplicating insertion, corresponding to the aggregate `Future` queue.

`FiniteDemandQueue.v` implements insertion and finite search, rather than
assuming a boolean reachability oracle. Insertion preserves old membership,
puts every newly seen vertex into the pending queue, never requeues an old
vertex, and increases seen and pending lengths equally. The safe-scanned
invariant says processed vertices are not targets and all their successors are
seen. It is vacuous immediately after initial seed insertion and is preserved
by every non-target scan step.

== Termination, capacity and target preservation

For a finite vertex inventory and adjacency closed inside it, seen vertices
are distinct and stay in the inventory. Hence their number is at most the
inventory length: this bounds the native tape whose entries are exactly the
newly marked vertices. The potential

```text
length(vertices) - length(seen) + length(pending)
```

decreases by exactly one at each non-target scan step, including steps that
discover more vertices. A budget of `length(vertices)` therefore suffices for
the complete initial search; there is no silent fuel-exhaustion false answer.
More generally, any false search result excludes every target-reaching graph
path from every initial seen vertex. A true-or-unfinished result is kept
conservatively. Instantiating this result with the existing concrete-edge
simulation yields `native_queue_filter_retains_all_pending_contexts`, removing
the independent `keep_relevant` premise for this queue implementation.

== Epochs and remaining interfaces

Fresh positive epochs differ from all old marks bounded by the previous epoch.
After the actual native `INT_MAX` reset, zeroed marks differ from the new epoch
one. The C implementation performs this reset before incrementing. Array
indices, representable integer counts and allocation success remain ordinary
C implementation preconditions. The two elementary epoch lemmas do not prove
machine arithmetic or arbitrary host memory safety.

PSTree edge generation, target/source coordinates, slot enumeration, aliases
between a current state and stored pending slots, and valid invariant summaries
for omitted backedges remain separate native correspondence interfaces. The
new proof does not establish their premises, full C/JSON extraction, semantic
graph completeness, NL validity or program safety. A cut graph is useful only
when the existing simulation/summary obligations justify its removed edges.
It cannot erase prefix debts or prove a false VC.

== Independent evidence

The separate module has 23 closed checks, compiled by Coq and checked with an
independent network-disabled kernel checker. It is an additive quality module;
the existing 1,008-module / 4,790-check core and measured 1,868-input runtime are
unchanged. Native checks directly include the frozen `DemandQuery.c`, rather
than reimplementing its queue. Independent Floyd closure covers all 65,536
four-vertex directed graphs, 16 target sets, four starts and two cut settings:
8,388,608 actual `FromPoint` calls per normal/sanitized executable, each with
queue bound and uniqueness checks. It forces 131,072 actual epoch resets per
executable. The explicit harness `CHECK` stays enabled despite the project's
disabled `assert` macro. These finite checks supplement the proof; they do not
replace it or prove all native graph/slot correspondence.

Initial harness linking/environment-type failures and proof-development
failures are preserved. Only the accepted receipt supplies kernel evidence.
No credential/configuration read or remote model call is involved. Actual
model quality/performance and current pure compatibility remain distinct goal
requirements.
