#include <stdbool.h>

int algoveri_unionfind_find(int i, int *parent, int n)
{
    if (i < 0 || i >= n) return i;
    int root = i;
    while (0 <= root && root < n && parent[root] != root) root = parent[root];
    while (0 <= i && i < n && parent[i] != i) {
        int next = parent[i];
        parent[i] = root;
        i = next;
    }
    return root;
}
