# Parent-linked composite tree with cached counts

Receive an arbitrary owned tree focused at a node with an empty left child. Allocate a new left leaf and recursively repair cached counts through all ancestors. Export the updated subtree counts from the original focus through the root, then free the complete tree. Return the final root count. The right subtree, all sibling subtrees and the ancestor directions are unrestricted. The resulting whole tree contains at most 10000 nodes. Output length equals focus-to-root node count and its storage is disjoint from the tree.

The model follows the upstream subtree/context proof structure. The ancestor context owns siblings and parent fields while excluding the focused subtree. All implemented bodies must be exported; implementation proofs are intentionally pending.
