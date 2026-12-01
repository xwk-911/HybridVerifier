# Complete QCP reference

All four implemented functions in the unchanged local C source are covered:
`imax`, `new_segment_node`, `algoveri_segmenttree_build_from_array`, and
`algoveri_segmenttree_query`. The public C gives only the query entry contract;
the annotated C also specifies and proves the implemented helpers. No helper
body is silently treated as an external axiom.

The query accepts any owned, finite, valid max segment tree, with arbitrary
live node IDs. Its precondition does not require that the tree was produced by
this file's builder or that IDs are contiguous or in preorder. Every recursive
child range uses the exact upstream midpoint `(low+high)/2`. Values are
nonnegative, as in the upstream specification, with the local signed-int C
representation. Owned fields and both descendant heaps are returned unchanged.

`QueryResult` states both the upper bound for every leaf in the requested
interval and an attained nonnegative result when that intersection is
nonempty. For an empty intersection it requires exactly INT_MIN. This extends
the contract to the partial and disjoint intervals needed by the actual
recursive calls; `ql < qr` is retained. `query_upstream` proves the complete
source postcondition for the source domain
`Low(tree) <= ql < qr <= High(tree)`: a nonnegative upper bound that actually
occurs at some index inside the query interval. The proof covers arbitrary
valid trees and all integer query bounds, not a bounded enumeration.

`Valid` expresses the recursive child structure, ranges and max equation.
`valid_source_equivalence` proves both directions against `SourceValid`,
which includes the source's complete recursive view-domain and
value-consistency conditions. `valid_view_unique` proves that the leaf view
is a finite function of its index. `valid_view` proves exact domain coverage,
nonnegative values, the stored upper bound and attainment of every node's max.
The recursive join proof handles both empty children, either nonempty child,
and both nonempty children, including duplicate maximum values.

The array builder is separately proved for any nonempty subinterval of the
owned input array whose values are nonnegative. The rest of that array is
unrestricted and preserved. Its caller-provided free pool may contain
arbitrary old field contents. The signed allocation counter must have room
for precisely `2*(high-low)-1` new nodes, and the final counter and unused
suffix are returned exactly. The helper postcondition proves full view
correspondence with the input array and exposes root fields so the actual
parent C reads of child values can be checked. The old pool prefix and other
unowned storage remain framed.

The 56 full native VC fields cover all four bodies: signed arithmetic, array
read permissions, allocation, every field write and read, recursive call
preconditions, both query return branches of the short-circuit conditions,
max combination, exact counters, and restoration of complete recursive tree
ownership. Every disjunctive obligation is proved through its full spatial
branch. The native goal is byte-bound to a fresh export; an independent module
checks every actual VC interface field. The pinned QCP translation and the
standard framework memory/address primitives remain trusted.

Reproduce from the shared workspace root:

```
python3 -B evaluation/maintenance/check_extension.py PV-bench-algoveri --case AlgoVeri/segmenttree_query --prove
python3 evaluation/checks/segmenttree-query-reference-20261112/check_finite_comparison.py
```

The second command compiles the original C under UBSan. It exhausts arrays of
lengths 1..6 over `{0,1,INT_MAX}`, builds with two offsets (including negative
values outside the built interval), then randomly relabels every live node ID
before querying. Its 2,184 builds and 116,424 queries check against direct
array maxima, including disjoint and partial queries and INT_MIN/INT_MAX
endpoints, while checking unchanged tree/input bytes and pool guards. These
finite checks supplement the full Rocq proof; their report is not a proof
receipt.
