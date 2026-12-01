Task: Left-Leaning Red-Black Tree Color Flip

Given an arbitrary left-leaning red-black tree node with two children of the opposite color, toggle the colors of the parent and both children. In the standard split-four-node case this changes a black parent with red children into a red parent with black children; the inverse toggle is supported as well. Keys, links, and all descendant subtrees must remain unchanged.

Return the unchanged local root index. The updated node array must represent exactly the same keys and links as before; only the three specified color fields may change, using `1` for red and `0` for black.

The C entry point accepts a caller-owned node array and an arbitrary root index, toggles exactly those three colors in place, and returns the unchanged root index. It does not construct a fixed three-node example.
