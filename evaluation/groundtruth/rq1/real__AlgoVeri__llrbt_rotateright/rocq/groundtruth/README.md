# Complete QCP reference

The unchanged indexed-node C implementation of right rotation has complete proofs
for all 3 native interface fields, including every generated safety field.
HeapTree owns every node's val/red/left/right fields and all descendants;
Empty is index -1, live indices use the C int range, colors are 0/1, and
recursive separation excludes aliasing/cycles. Arbitrary descendant subtrees
are retained in the exact post-state model.

The color flip requires the upstream opposite parent/child colors and equal
child colors, without requiring a BST or a balanced initial tree. It toggles
all three colors, preserves the BST truth value, inorder elements and black
height. Rotations require a BST and the appropriate red child, retain strict
ordering and the full inorder sequence (hence the set-valued upstream view),
copy the parent's color to the new root, color the old root red, and preserve
black height. No extra initial balance or LLRBT red-property assumption is
introduced beyond the relevant upstream operation's preconditions.

The helper's bst_recursive lemma proves the public inorder definition is
equivalent to recursive strict BST ordering. Height represents invalid black
height as None; height_positive and black_height_upstream prove its projection
exactly equals the upstream recursive integer definition with invalid=-1.
Black-height preservation is proved even on invalid/unbalanced subtrees.

Reproduce from the shared workspace root:
python3 -B evaluation/maintenance/check_extension.py PV-bench-algoveri --case AlgoVeri/llrbt_rotateright --prove
