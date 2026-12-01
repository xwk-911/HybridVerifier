Task: Left-Leaning Red-Black Tree Right Rotation

Given an arbitrary LLRBT subtree with two consecutive red links on the left side, perform the standard right rotation used to repair that imbalance. The old left child becomes the new root of the local subtree, the old root becomes its right child, and every surrounding child subtree must be preserved.

Return the new local root index. The updated node array must preserve the represented key set and binary-search-tree order, while exposing that the old left child became the new root, the old root became red, and all transfer subtrees were retained.

The C entry point accepts a caller-owned node array and an arbitrary subtree root index, updates the affected links and colors in place, and returns the new root index. It does not construct a fixed three-node example.
