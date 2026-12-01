Task: Left-Leaning Red-Black Tree Delete

Given a set represented by a left-leaning red-black search tree, remove a target value while preserving the tree's search order and balancing invariants. The intended algorithm is the standard top-down deletion procedure: before descending into a child that may contain the target, move a red link toward that child when necessary, then repair the tree on the way back up using rotations and color flips.

Return the preorder list of `(key, color)` pairs for the resulting tree, using `1` for red and `0` for black. The resulting tree must contain exactly the original values except for the deleted value, preserve search-tree order, and expose enough color structure to check the LLRBT balancing conditions.

The C implementation stores LLRBT nodes in a caller-owned node array and uses integer child indices instead of heap pointers. Deletion still follows the top-down LLRBT procedure with red-link movement, delete-min, rotations, and color flips.
