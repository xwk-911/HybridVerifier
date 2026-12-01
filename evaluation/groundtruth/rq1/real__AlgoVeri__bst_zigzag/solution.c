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

static int rotate_left(TreeNode *nodes, int root)
{
    int child = nodes[root].right;
    nodes[root].right = nodes[child].left;
    nodes[child].left = root;
    return child;
}

/* Perform the standard left-right zig-zag step on an arbitrary BST subtree.
 * Precondition: root, root.left, and root.left.right are valid nodes. */
int algoveri_bst_zigzag(TreeNode *nodes, int root)
{
    nodes[root].left = rotate_left(nodes, nodes[root].left);
    return rotate_right(nodes, root);
}
