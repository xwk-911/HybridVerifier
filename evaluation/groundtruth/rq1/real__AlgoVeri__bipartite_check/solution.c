int algoveri_bipartite_check(int n, int m, int *u, int *v, int *color, int *adj, int *q)
{
    for (int i = 0; i < n * n; i++) { adj[i] = 0; }
    for (int i = 0; i < n; i++) { color[i] = -1; }
    for (int i = 0; i < m; i++) {
        adj[u[i] * n + v[i]] = 1;
        adj[v[i] * n + u[i]] = 1;
    }
    int ok = 1;
    for (int s = 0; s < n; s++) {
        if (color[s] < 0) {
        int h = 0, t = 0;
        { q[t] = s; t++; }
        color[s] = 0;
        while (h < t) {
            int x = q[h]; h++;
            for (int y = 0; y < n; y++) {
                if (adj[x * n + y]) {
                if (color[y] < 0) {
                    color[y] = 1 - color[x];
                    { q[t] = y; t++; }
                } else if (color[y] == color[x]) {
                    ok = 0;
                }
                }
            }
        }
        }
    }
    return ok;
}
