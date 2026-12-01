Task: Binary Search Tree Zig-Zig Rotation

Given an arbitrary binary-search-tree subtree where a node, its parent, and its grandparent form a left-left chain, perform the standard two right rotations that move the deepest node above both ancestors. All surrounding child subtrees may be non-empty and must remain attached in the standard rotation positions.

Return the new local root index. The updated node array must preserve exactly the same set of values and binary-search-tree ordering, while exposing that the deepest node of the left-left chain became the new root and every other subtree kept its inorder position.

The C entry point accepts a caller-owned node array and the grandparent root index, updates only the affected child links, and returns the new root index. This matches the left-left operation in the Dafny, Verus, and Lean specifications.
