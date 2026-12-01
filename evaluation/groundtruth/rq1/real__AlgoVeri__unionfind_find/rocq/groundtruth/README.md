# Complete union-find find reference

The executable C body is unchanged. Its first loop follows parent links to a
root; its second loop redirects visited parent links to that root. The public
specification preserves the complete upstream is_valid invariant, parent
length, all node representatives and the exact spec_find answer for the input.
The returned root is constrained by both the initial and resulting state:
it equals the original representative, and Stable preserves every original
representative. No path-specific or searched-node-only stability substitute is
used.

The local C adaptation has no rank pointer parameter and never reads or
writes rank storage. The immutable rank sequence is therefore a mathematical
ghost argument. Valid copies the original rank range and strict increase on
nonroot parent links, and it is retained with the identical rank sequence in
the postcondition. This does not add an initialization/reachability restriction
beyond upstream is_valid or allocate fictitious C rank storage. The caller
supplies one owned parent array and an input node in range; n<=INT_MAX restates
the C parameter type. Invalid-node early returns are outside the original
method's legal input domain.

OuterGuard/InnerGuard copy the exact upstream guarded recursion. UpstreamFind
is that recursive relation. findfuel_upstream proves the evaluator's
length(parent) bound sufficient on all valid nodes using the strictly
decreasing measure length(parent)-rank[node]. upstream_find_unique proves
determinism, and representative_upstream connects the public Representative
function to that exact relation and to an actual root in range.

For compression, representative_rank proves strict increase to a distinct
root. valid_redirect proves that replacing the parent of the visited node by
that higher-rank root preserves Valid. redirect_eval transforms every original
find derivation into a new one, taking account of all ancestors that may pass
through the changed link. compress_stable consequently preserves every node's
representative. The second loop composes this result across the full mutable
parent array, while the saved next node remains in the same component.

The complete native VC interface has 19 fields, covering both loops, safety,
all array read/write permissions, returned representative and global stability.
Acceptance requires fresh byte-identical VC export, all reference proofs,
and an independent complete-interface audit. No task-specific assumed or
admitted declarations are used. QCP's translation and generic framework
primitives remain trusted.

Reproduce from the shared workspace root:
python3 -B evaluation/maintenance/check_extension.py PV-bench-algoveri --case AlgoVeri/unionfind_find --prove
