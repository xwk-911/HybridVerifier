struct node {
    struct node *left;
    struct node *right;
    struct node *parent;
    int count;
};
struct node *alloc_node(void)
;
void release_node(struct node *p)
;
static int subtree_get_count(struct node *node)
{
    int result = 0;
    if (node == 0) {
    } else {
        result = node->count;
    }
    return result;
}
static int tree_get_count(struct node *node)
{
    int result = subtree_get_count(node);
    return result;
}
static void fixup_ancestors(struct node *node, struct node *parent, int count)
{
    if (parent == 0) {
    } else {
        struct node *left = parent->left;
        struct node *right = parent->right;
        struct node *grandparent = parent->parent;
        int left_count = 0;
        int right_count = 0;
        if (node == left) {
            left_count = count;
            right_count = subtree_get_count(right);
        } else {
            left_count = subtree_get_count(left);
            right_count = count;
        }
        int parent_count = 1 + left_count + right_count;
        parent->count = parent_count;
        fixup_ancestors(parent, grandparent, parent_count);
    }
}
static struct node *tree_add_left(struct node *node)
{
    struct node *n = alloc_node();
    n->left = 0;
    n->right = 0;
    n->parent = node;
    n->count = 1;
    node->left = n;
    fixup_ancestors(n, node, 1);
    return n;
}
static struct node *tree_get_parent(struct node *node)
{
    struct node *parent = node->parent;
    return parent;
}
static int tree_has_parent(struct node *node)
{
    struct node *parent = node->parent;
    return parent != 0;
}
static void dispose_node(struct node *node)
{
    if (node == 0) {
    } else {
        struct node *left = node->left;
        dispose_node(left) ;
        struct node *right = node->right;
        dispose_node(right) ;
        release_node(node);
    }
}
static void tree_dispose(struct node *node)
{
    dispose_node(node);
}
int composite_insert_count_client(struct node *focus, int n, int *counts)
{
    struct node *leaf = tree_add_left(focus);
    struct node *node = tree_get_parent(leaf);
    int i = 0;
    for (;;) {
        counts[i] = tree_get_count(node);
        i++;
        if (!tree_has_parent(node)) {
            break;
        }
        node = tree_get_parent(node);
    }
    int total = counts[i - 1];
    tree_dispose(node);
    return total;
}
