# Complete QCP reference

The unchanged C implementation calls its verified rotate_right helper twice.
The helper contract exposes an exact rotated recursive tree and equal inorder
sequence without assuming a BST. The top-level contract requires a strict BST
and gives the exact left-left double-rotation result, including the grandchild
root, all four arbitrary descendant subtrees, strict BST order and unchanged
inorder sequence (hence unchanged set-valued upstream view).

The two helper VC fields and three top-level/call-interface fields are all
proved. Each fresh native export must include both implemented C functions;
no implementation is treated as an external assumed contract. HeapTree uses
separately owned fields and recursive descendants, excluding cycles/aliasing.
Empty subtrees use index -1 and live indices have the C int range.

Reproduce from the shared workspace root:
python3 -B evaluation/maintenance/check_extension.py PV-bench-algoveri --case AlgoVeri/bst_zigzig --prove

The checked helper lemma bst_recursive proves equivalence between the public
strict inorder ordering definition and the upstream recursive BST condition
(recursively valid left/right subtrees and all left keys < node < all right
keys). The conversion is proved for arbitrary finite trees, not assumed.
