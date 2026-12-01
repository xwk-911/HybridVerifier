typedef struct RBNode {
    int val;
    int red;
    int left;
    int right;
} RBNode;

static int new_rb_node(RBNode *nodes, int *used, int val, int red)
{
    int idx = *used;
    nodes[idx].val = val;
    nodes[idx].red = red;
    nodes[idx].left = -1;
    nodes[idx].right = -1;
    *used = idx + 1;
    return idx;
}

static int is_red(RBNode *nodes, int idx)
{
    if (idx < 0) return 0;
    return nodes[idx].red != 0;
}

static int left_of(RBNode *nodes, int idx)
{
    if (idx < 0) return -1;
    return nodes[idx].left;
}

static int rotate_left_rb(RBNode *nodes, int h)
{
    if (h < 0) return h;
    int x = nodes[h].right;
    if (x < 0) return h;
    nodes[h].right = nodes[x].left;
    nodes[x].left = h;
    nodes[x].red = nodes[h].red;
    nodes[h].red = 1;
    return x;
}

static int rotate_right_rb(RBNode *nodes, int h)
{
    if (h < 0) return h;
    int x = nodes[h].left;
    if (x < 0) return h;
    nodes[h].left = nodes[x].right;
    nodes[x].right = h;
    nodes[x].red = nodes[h].red;
    nodes[h].red = 1;
    return x;
}

static void flip_colors_rb(RBNode *nodes, int h)
{
    if (h < 0) return;
    if (nodes[h].left < 0) return;
    if (nodes[h].right < 0) return;
    nodes[h].red = 1 - nodes[h].red;
    nodes[nodes[h].left].red = 1 - nodes[nodes[h].left].red;
    nodes[nodes[h].right].red = 1 - nodes[nodes[h].right].red;
}

static int fixup_rb(RBNode *nodes, int h)
{
    if (h < 0) return h;
    if (is_red(nodes, nodes[h].right) && !is_red(nodes, nodes[h].left)) {
        h = rotate_left_rb(nodes, h);
    }
    if (is_red(nodes, nodes[h].left) && is_red(nodes, left_of(nodes, nodes[h].left))) {
        h = rotate_right_rb(nodes, h);
    }
    if (is_red(nodes, nodes[h].left) && is_red(nodes, nodes[h].right)) {
        flip_colors_rb(nodes, h);
    }
    return h;
}

static int llrbt_insert_node(RBNode *nodes, int h, int val, int *used)
{
    if (h < 0) return new_rb_node(nodes, used, val, 1);
    if (val < nodes[h].val) {
        nodes[h].left = llrbt_insert_node(nodes, nodes[h].left, val, used);
    } else if (val > nodes[h].val) {
        nodes[h].right = llrbt_insert_node(nodes, nodes[h].right, val, used);
    }
    return fixup_rb(nodes, h);
}

static int move_red_left(RBNode *nodes, int h)
{
    flip_colors_rb(nodes, h);
    if (h >= 0 && nodes[h].right >= 0 && is_red(nodes, nodes[nodes[h].right].left)) {
        nodes[h].right = rotate_right_rb(nodes, nodes[h].right);
        h = rotate_left_rb(nodes, h);
        flip_colors_rb(nodes, h);
    }
    return h;
}

static int move_red_right(RBNode *nodes, int h)
{
    flip_colors_rb(nodes, h);
    if (h >= 0 && is_red(nodes, left_of(nodes, nodes[h].left))) {
        h = rotate_right_rb(nodes, h);
        flip_colors_rb(nodes, h);
    }
    return h;
}

static int min_node(RBNode *nodes, int h)
{
    int cur = h;
    while (cur >= 0 && nodes[cur].left >= 0) {
        cur = nodes[cur].left;
    }
    return cur;
}

static int delete_min_node(RBNode *nodes, int h)
{
    if (h < 0) return -1;
    if (nodes[h].left < 0) return -1;
    if (!is_red(nodes, nodes[h].left) && !is_red(nodes, left_of(nodes, nodes[h].left))) {
        h = move_red_left(nodes, h);
    }
    nodes[h].left = delete_min_node(nodes, nodes[h].left);
    return fixup_rb(nodes, h);
}

static int llrbt_delete_node(RBNode *nodes, int h, int val)
{
    if (h < 0) return -1;
    if (val < nodes[h].val) {
        if (nodes[h].left >= 0 && !is_red(nodes, nodes[h].left) && !is_red(nodes, left_of(nodes, nodes[h].left))) {
            h = move_red_left(nodes, h);
        }
        nodes[h].left = llrbt_delete_node(nodes, nodes[h].left, val);
    } else {
        if (is_red(nodes, nodes[h].left)) {
            h = rotate_right_rb(nodes, h);
        }
        if (val == nodes[h].val && nodes[h].right < 0) {
            return -1;
        }
        if (nodes[h].right >= 0 && !is_red(nodes, nodes[h].right) && !is_red(nodes, left_of(nodes, nodes[h].right))) {
            h = move_red_right(nodes, h);
        }
        if (val == nodes[h].val) {
            int x = min_node(nodes, nodes[h].right);
            if (x >= 0) {
                nodes[h].val = nodes[x].val;
                nodes[h].right = delete_min_node(nodes, nodes[h].right);
            }
        } else {
            nodes[h].right = llrbt_delete_node(nodes, nodes[h].right, val);
        }
    }
    return fixup_rb(nodes, h);
}

static void preorder_rb_pairs(RBNode *nodes, int root, int *out, int *len)
{
    if (root < 0) return;
    out[*len] = nodes[root].val;
    *len = *len + 1;
    out[*len] = nodes[root].red;
    *len = *len + 1;
    preorder_rb_pairs(nodes, nodes[root].left, out, len);
    preorder_rb_pairs(nodes, nodes[root].right, out, len);
}

int algoveri_llrbt_delete(int val, int *a, int n, int *out, RBNode *nodes, int *used)
{
    int root = -1;
    for (int i = 0; i < n; i++) {
        root = llrbt_insert_node(nodes, root, a[i], used);
        if (root >= 0) nodes[root].red = 0;
    }
    if (root >= 0) {
        if (!is_red(nodes, nodes[root].left) && !is_red(nodes, nodes[root].right)) {
            nodes[root].red = 1;
        }
        root = llrbt_delete_node(nodes, root, val);
        if (root >= 0) nodes[root].red = 0;
    }
    int len = 0;
    preorder_rb_pairs(nodes, root, out, &len);
    return len;
}
