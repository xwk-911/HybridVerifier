Task: Left-Leaning Red-Black Tree Insert

Given a left-leaning red-black search tree and a value, insert the value using ordinary binary-search-tree descent and then restore the LLRBT invariants while returning from recursion. The fix-up order is the standard one: rotate left to eliminate a right-leaning red link, rotate right to repair two consecutive left red links, and flip colors to split a temporary four-node.

Return the preorder list of `(key, color)` pairs for the resulting tree, using `1` for red and `0` for black. The resulting tree must represent the original set plus the inserted value, preserve search-tree order, and expose enough color structure to check the LLRBT balancing conditions.

The C implementation stores LLRBT nodes in a caller-owned node array and uses integer child indices instead of heap pointers. Insertion still performs BST descent followed by the standard rotate-left, rotate-right, and color-flip fix-up steps.
