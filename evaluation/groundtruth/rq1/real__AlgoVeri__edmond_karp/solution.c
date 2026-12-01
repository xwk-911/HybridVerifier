#include <stdbool.h>
#include <limits.h>
#include <stdint.h>
#include <stdlib.h>

int64_t algoveri_edmond_karp(int n, int s, int t, int m, int *u, int *v, int *c)
{
    // The task permits a 1000-vertex simple graph with 100000-capacity arcs.
    // Its total capacity need not fit in int, so retain the residual matrix
    // and accumulated value in int64_t rather than excluding valid inputs.
    int64_t *cap = calloc((size_t)n * (size_t)n, sizeof(int64_t));
    int64_t flow = 0;
    for (int i = 0; i < m; i++) cap[u[i] * n + v[i]] += c[i];
    while (1) {
        int *par = malloc(n * sizeof(int));
        int *q = malloc(n * sizeof(int));
        for (int i = 0; i < n; i++) par[i] = -1;
        int h = 0, qt = 0;
        q[qt] = s;
        qt++;
        par[s] = s;
        while (h < qt && par[t] < 0) {
            int x = q[h];
            h++;
            for (int y = 0; y < n; y++) if (par[y] < 0 && cap[x * n + y] > 0) {
                par[y] = x;
                q[qt] = y;
                qt++;
            }
        }
        if (par[t] < 0) {
            free(par);
            free(q);
            break;
        }
        int64_t aug = INT64_MAX;
        for (int y = t; y != s; y = par[y]) if (cap[par[y] * n + y] < aug) aug = cap[par[y] * n + y];
        for (int y = t; y != s; y = par[y]) {
            cap[par[y] * n + y] -= aug;
            cap[y * n + par[y]] += aug;
        }
        flow += aug;
        free(par);
        free(q);
    }
    free(cap);
    return flow;
}
