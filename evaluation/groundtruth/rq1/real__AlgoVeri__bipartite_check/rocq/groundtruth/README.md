# Complete QCP bipartite-coloring reference

All 85 actual native VC interface fields are proved for the complete C body:
38 arithmetic safety, 19 array permission and 28 state/return fields. The
canonical automatic/manual proofs implement the entire VC_Correct module.
Qualification freshly exports the C body, compares exact native goal bytes,
recompiles the current libraries/proofs and checks every field through an
independent interface, including assumption output. No admitted task proof
or task-local axiom is introduced. QCP translation and the framework's
separation-logic primitives remain trusted.

solution_spec.c supplies only the actual entry contract. The annotated
reference adds all loop invariants and internal assertions. Both have the
normalized source's executable C tokens. The source patch lowers three
queue-counter postfix operations into explicit sequencing and adds compound
bodies around the unchanged statements. The first adaptation is hash-bound
and archived; the new brace-only migration preserves its runtime tokens.
Exact zero-fuzz patch replay starts from the original upstream C file.

The upstream Dafny specification permits any well-formed directed adjacency
graph. Proper preserves its Boolean coloring definition, including all edge
endpoint bounds. C stores edges symmetrically: sym_edge, proper_sym and
bipartite_sym prove that this preserves exactly the source coloring and
non-colorability requirements. No symmetry input precondition is added.
BipartiteAnswer encodes Some(colors) as return 1 with the actual integer
output converted to a Boolean sequence; return 0 means that no source-valid
Boolean coloring exists. Empty graphs and edge arrays are permitted.

The representation uses separated, valid u/v, color, adjacency and n-slot
queue arrays, nonnegative C-int dimensions and n*n<=INT_MAX for actual matrix
arithmetic. No arbitrary small graph, edge-count, degree or component bound
is imposed. Repeated edges, arbitrary edge order, self loops and disconnected
graphs remain valid inputs. Inputs and GraphEdges/Neighbors relate the edge
arrays to the source graph and prove all endpoints well formed.

Extendible records that any existing graph coloring can be chosen to agree
with already assigned vertices. At a new component, flip_proper and
root_extension flip all unseen colors when necessary, permitting the actual
C root assignment to zero without assuming a particular solution. Each
opposite assignment extends this agreement. coloring_conflict derives that
no valid coloring exists when two adjacent assigned vertices have equal
colors. The zero failure flag remains sound while C continues scanning.

Component records the frozen outer-loop state, exact union of old assigned
vertices with the current NoDup queue, preserved old colors, vertex bounds
and the current failure flag. Processed and RowClosed account for every
scanned outgoing edge. component_discover and row_discover prove the actual
color/queue updates; row_skip, row_different and row_conflict cover the other
branches. A still-unseen valid vertex proves strict room in the exact n-slot
queue. component_finish closes each component, and outer_answer proves both
branches of the source result after every vertex has been visited.

The full color and adjacency arrays and unchanged input arrays are returned.
The queue is reusable scratch storage: each connected component resets its
head/tail and may overwrite an earlier component's prefix. The postcondition
returns ownership of the entire queue without promising an untouched suffix
or one global component queue. forget_queue converts the initialized prefix
and remaining ownership into full scratch ownership at each component end.

Twenty-eight key graph/coloring/component/transition theorems are individually
assumption-audited and closed under the global context. Independent UBSan
checks cover 70,101 cases and 140,202 original/normalized C calls: all 66,067
directed graphs from zero through four vertices, 4,000 random duplicate-edge,
edge-order and planted-coloring cases, and larger families through 1024
vertices. The oracles enumerate all Boolean assignments for small graphs and
use independent parity union-find constraints for larger inputs. They also
check actual success colors, exact symmetric adjacency, readonly input bytes,
all output guards and original/normalized equality. These finite checks
supplement the complete native proofs.

Qualification: evaluation/checks/extension-20261113T022301Z-f9a068b7/result.json.
Source/specification/patch/assumption/finite-check audit:
evaluation/checks/bipartite-check-reference-20261113/reference-audit.json.
