typedef struct RBNode {
    int val;
    int red;
    int left;
    int right;
} RBNode;

/* Rotate an arbitrary LLRBT subtree right around a red left child.
 * Precondition: root and nodes[root].left are valid node indices. */
int algoveri_llrbt_rotateright(RBNode *nodes, int root)
{
    int child = nodes[root].left;
    nodes[root].left = nodes[child].right;
    nodes[child].right = root;
    nodes[child].red = nodes[root].red;
    nodes[root].red = 1;
    return child;
}
