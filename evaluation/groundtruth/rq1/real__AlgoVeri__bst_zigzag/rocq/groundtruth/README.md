# Complete QCP reference

The unchanged C implementation rotates the left child left, writes the parent
link, then rotates the parent right. Both implemented rotation helpers have
proved contracts that preserve all recursively owned subtrees and exact
inorder sequences. The top-level contract gives the exact grandchild-rooted
result with four arbitrary subtrees, strict BST order and unchanged inorder
sequence, implying preservation of the upstream set-valued view.

All nine native fields for all three implemented functions are proved. This
includes the parent's field ownership framed around the first helper call,
reassembly of the intermediate whole-tree predicate, the second call interface,
and final functional correctness. No implemented helper is treated as an
external assumed contract. HeapTree's recursive separation excludes cycles and
aliasing; Empty uses index -1 and live indices have the C int range.

Reproduce from the shared workspace root:
python3 -B evaluation/maintenance/check_extension.py PV-bench-algoveri --case AlgoVeri/bst_zigzag --prove

The checked helper lemma bst_recursive proves equivalence between the public
strict inorder ordering definition and the upstream recursive BST condition
(recursively valid left/right subtrees and all left keys < node < all right
keys). The conversion is proved for arbitrary finite trees, not assumed.
