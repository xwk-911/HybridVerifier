Task: Binary Search Tree Zig-Zag Rotation

Given an arbitrary binary-search-tree subtree where a node is the right child of a left child, perform the standard left-right double rotation that moves the node above its parent and grandparent. All surrounding child subtrees may be non-empty and must remain attached in the standard rotation positions.

Return the new local root index. The updated node array must preserve exactly the same set of values and binary-search-tree ordering, while exposing that the middle node of the bend became the new root and every other subtree kept its inorder position.

The C entry point accepts a caller-owned node array and the grandparent root index, updates only the affected child links, and returns the new root index. This matches the left-right operation in the Dafny, Verus, and Lean specifications.
