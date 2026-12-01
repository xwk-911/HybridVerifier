typedef struct RBNode {
    int val;
    int red;
    int left;
    int right;
} RBNode;

/* Toggle the colors of an arbitrary node and both of its children.
 * Precondition: root and both child indices are valid. */
int algoveri_llrbt_flipcolor(RBNode *nodes, int root)
{
    int left = nodes[root].left;
    int right = nodes[root].right;
    nodes[root].red = 1 - nodes[root].red;
    nodes[left].red = 1 - nodes[left].red;
    nodes[right].red = 1 - nodes[right].red;
    return root;
}
