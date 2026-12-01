typedef struct TreeNode {
    int val;
    int left;
    int right;
} TreeNode;

static int rotate_right(TreeNode *nodes, int root)
{
    int child = nodes[root].left;
    nodes[root].left = nodes[child].right;
    nodes[child].right = root;
    return child;
}

/* Perform the standard left-left zig-zig step on an arbitrary BST subtree.
 * Precondition: root, root.left, and root.left.left are valid nodes. */
int algoveri_bst_zigzig(TreeNode *nodes, int root)
{
    root = rotate_right(nodes, root);
    return rotate_right(nodes, root);
}
