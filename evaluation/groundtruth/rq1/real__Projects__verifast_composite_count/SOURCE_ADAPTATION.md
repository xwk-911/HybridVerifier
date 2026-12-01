# Parent links and cached subtree counts

The pinned VeriFast examples/composite3.c contains implementations and proof
annotations for subtree count access, ancestor repair, child insertion, focus
navigation and disposal. The local artifact, revision and hash are in
manifest.json. Its original verifier has not been replayed.

The adaptation retains subtree_get_count, tree_get_count, recursive
fixup_ancestors, tree_add_left, tree_get_parent, tree_has_parent, dispose_node and
tree_dispose. Unused child loads used only for upstream proof bookkeeping are
omitted. A typed successful allocator replaces abort-on-failure branches. The
whole resulting tree is bounded by 10000 nodes, including the new leaf, to make
every count addition fit signed int.

The public client receives a preexisting finite tree focused at any node whose
left child is empty. It imposes no restriction on the right subtree, sibling
shapes or ancestor directions. A left insertion returns the new leaf as focus;
parent navigation returns to the original focus and then walks to the root,
recording each repaired cached count. The complete tree is finally released.
Construction and unrelated navigation bodies lie outside this call chain.

The model follows the upstream subtree/context split. Subtree owns the focused
node and descendants, including backlinks and exact cached counts. Above owns
ancestors and siblings but excludes that focus. During insertion, the new leaf
has count one while the old context still represents child count zero; recursive
repair updates the context parameter to one. Parent navigation combines an
ancestor with the current subtree and leaves the outer context separate.

CountPath and Total describe the public output and return value independently
of fresh allocation addresses. Eight kernel-checked pure lemmas establish
nonnegative sizes, total monotonicity, ancestor count bounds, path length,
nonemptiness and final root count. They contain no task assumptions and do not
establish correctness of the C implementation. All native obligations are
exported and typechecked; implementation proofs remain intentionally pending.

Independent finite C checks build arbitrary test shapes without the adapted
construction operations, inspect every parent/child link and cached count after
insertion, verify untouched nonancestor nodes, and observe actual final disposal.
Those checks are supplementary finite evidence rather than proofs of the full
native domain. Public, raw and annotated C have identical executable tokens;
only the public entry and environment-interface contracts remain in public C.
