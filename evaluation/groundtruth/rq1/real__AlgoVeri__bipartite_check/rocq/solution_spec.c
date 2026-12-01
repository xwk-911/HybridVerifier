/*@ Extern Coq (Inputs : Z -> list Z -> list Z -> Prop)
 (BipartiteAnswer : Z -> list Z -> list Z -> list Z -> Z -> Prop) */
/*@ Import Coq Require Import PVbenchAlgoVeri.AlgoVeri.bipartite_check.rocq.spec_lib */

int algoveri_bipartite_check(int n, int m, int *u, int *v, int *color, int *adj, int *q)
/*@ With (us : list Z) (vs : list Z)
 Require 0 <= n && n <= 2147483647 && n*n <= 2147483647 && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,us,vs) &&
 IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::undef_full(color,n) * IntArray::undef_full(adj,n*n) * IntArray::undef_full(q,n)
 Ensure exists (colors : list Z) (matrix : list Z), BipartiteAnswer(n,us,vs,colors,__return) &&
 IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(color,n,colors) * IntArray::full(adj,n*n,matrix) * IntArray::undef_full(q,n) */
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
