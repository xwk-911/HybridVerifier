/*@ Extern Coq (Inputs : Z -> list Z -> list Z -> Prop)
 (BipartiteAnswer : Z -> list Z -> list Z -> list Z -> Z -> Prop) */
/*@ Extern Coq
 (ConstantValues : list Z -> Z -> Prop)
 (MatrixPrefix : Z -> list Z -> list Z -> list Z -> Z -> Prop)
 (ColoringState : Z -> list Z -> list Z -> list Z -> Z -> Prop)
 (ColoredPrefix : list Z -> Z -> Prop)
 (AllColoredClosed : Z -> list Z -> list Z -> list Z -> Z -> Prop)
 (QueueVertices : Z -> list Z -> list Z -> Z -> Prop)
 (PendingClosed : Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Prop)
 (ScanningClosed : Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Prop)
 */
/*@ Import Coq Require Import PVbenchAlgoVeri.AlgoVeri.bipartite_check.rocq.spec_lib */

int algoveri_bipartite_check(int n, int m, int *u, int *v, int *color, int *adj, int *q)
/*@ With (us : list Z) (vs : list Z)
 Require 0 <= n && n <= 2147483647 && n*n <= 2147483647 && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,us,vs) &&
 IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::undef_full(color,n) * IntArray::undef_full(adj,n*n) * IntArray::undef_full(q,n)
 Ensure exists (colors : list Z) (matrix : list Z), BipartiteAnswer(n,us,vs,colors,__return) &&
 IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(color,n,colors) * IntArray::full(adj,n*n,matrix) * IntArray::undef_full(q,n) */
{
    /*@ Inv Assert
      exists (a : list Z),
      n == n@pre && m == m@pre && u == u@pre && v == v@pre &&
      color == color@pre && adj == adj@pre && q == q@pre &&
      0 <= n && n <= 2147483647 && n*n <= 2147483647 &&
      0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,us,vs) &&
      0 <= i && i <= n*n && Zlength(a) == i && ConstantValues(a,0) &&
      IntArray::full(u,m,us) * IntArray::full(v,m,vs) *
      IntArray::seg(adj,0,i,a) * IntArray::undef_seg(adj,i,n*n) *
      IntArray::undef_full(color,n) * IntArray::undef_full(q,n)
    */
    for (int i = 0; i < n * n; i++) { adj[i] = 0; }
    /*@ Inv Assert
      exists (a : list Z) (c : list Z),
      n == n@pre && m == m@pre && u == u@pre && v == v@pre &&
      color == color@pre && adj == adj@pre && q == q@pre &&
      0 <= n && n <= 2147483647 && n*n <= 2147483647 &&
      0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,us,vs) &&
      0 <= i && i <= n && Zlength(c) == i && ConstantValues(c,-1) &&
      MatrixPrefix(n,us,vs,a,0) &&
      IntArray::full(u,m,us) * IntArray::full(v,m,vs) *
      IntArray::full(adj,n*n,a) * IntArray::seg(color,0,i,c) *
      IntArray::undef_seg(color,i,n) * IntArray::undef_full(q,n)
    */
    for (int i = 0; i < n; i++) { color[i] = -1; }
    /*@ Inv Assert
      exists (a : list Z) (c : list Z),
      n == n@pre && m == m@pre && u == u@pre && v == v@pre &&
      color == color@pre && adj == adj@pre && q == q@pre &&
      0 <= n && n <= 2147483647 && n*n <= 2147483647 &&
      0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,us,vs) &&
      0 <= i && i <= m && Zlength(c) == n && ConstantValues(c,-1) &&
      MatrixPrefix(n,us,vs,a,i) &&
      IntArray::full(u,m,us) * IntArray::full(v,m,vs) *
      IntArray::full(adj,n*n,a) * IntArray::full(color,n,c) *
      IntArray::undef_full(q,n)
    */
    for (int i = 0; i < m; i++) {
        /*@ Inputs(n,us,vs) && m == Zlength(us) && 0 <= i && i < m
            which implies
            Inputs(n,us,vs) && m == Zlength(us) && 0 <= i && i < m &&
            0 <= us[i] && us[i] < n && 0 <= vs[i] && vs[i] < n &&
            0 <= us[i]*n+vs[i] && us[i]*n+vs[i] < n*n &&
            0 <= vs[i]*n+us[i] && vs[i]*n+us[i] < n*n */
        adj[u[i] * n + v[i]] = 1;
        adj[v[i] * n + u[i]] = 1;
    }
    int ok = 1;
    /*@ Inv Assert
      exists (a : list Z) (c : list Z),
      n == n@pre && m == m@pre && u == u@pre && v == v@pre &&
      color == color@pre && adj == adj@pre && q == q@pre &&
      0 <= n && n <= 2147483647 && n*n <= 2147483647 &&
      0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,us,vs) &&
      0 <= s && s <= n && MatrixPrefix(n,us,vs,a,m) &&
      ColoringState(n,us,vs,c,ok) && ColoredPrefix(c,s) &&
      AllColoredClosed(n,us,vs,c,ok) &&
      IntArray::full(u,m,us) * IntArray::full(v,m,vs) *
      IntArray::full(adj,n*n,a) * IntArray::full(color,n,c) *
      IntArray::undef_full(q,n)
    */
    for (int s = 0; s < n; s++) {
        if (color[s] < 0) {
        int h = 0, t = 0;
        { q[t] = s; t++; }
        color[s] = 0;
        /*@ Inv Assert
      exists (a : list Z) (c : list Z) (queue : list Z),
      n == n@pre && m == m@pre && u == u@pre && v == v@pre &&
      color == color@pre && adj == adj@pre && q == q@pre &&
      0 <= n && n <= 2147483647 && n*n <= 2147483647 &&
      0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,us,vs) &&
      0 <= s && s < n && MatrixPrefix(n,us,vs,a,m) &&
      ColoringState(n,us,vs,c,ok) && ColoredPrefix(c,s) &&
      0 <= c[s] && QueueVertices(n,c,queue,t) &&
      0 <= h && h <= t && t <= n &&
      PendingClosed(n,us,vs,c,queue,ok,h,t) &&
      IntArray::full(u,m,us) * IntArray::full(v,m,vs) *
      IntArray::full(adj,n*n,a) * IntArray::full(color,n,c) *
      IntArray::seg(q,0,t,queue) * IntArray::undef_seg(q,t,n)
    */
    while (h < t) {
            int x = q[h]; h++;
            /*@ Inv Assert
      exists (a : list Z) (c : list Z) (queue : list Z),
      n == n@pre && m == m@pre && u == u@pre && v == v@pre &&
      color == color@pre && adj == adj@pre && q == q@pre &&
      0 <= n && n <= 2147483647 && n*n <= 2147483647 &&
      0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,us,vs) &&
      0 <= s && s < n && MatrixPrefix(n,us,vs,a,m) &&
      ColoringState(n,us,vs,c,ok) && ColoredPrefix(c,s) &&
      0 <= c[s] && QueueVertices(n,c,queue,t) &&
      1 <= h && h <= t && t <= n && 0 <= y && y <= n &&
      x == queue[h-1] && 0 <= x && x < n && 0 <= c[x] &&
      0 <= x*n && x*n <= n*n-n &&
      ScanningClosed(n,us,vs,c,queue,ok,h,t,x,y) &&
      IntArray::full(u,m,us) * IntArray::full(v,m,vs) *
      IntArray::full(adj,n*n,a) * IntArray::full(color,n,c) *
      IntArray::seg(q,0,t,queue) * IntArray::undef_seg(q,t,n)
    */
    for (int y = 0; y < n; y++) {
                if (adj[x * n + y]) {
                if (color[y] < 0) {
                    /*@ Assert
      exists (a : list Z) (c : list Z) (queue : list Z),
      n == n@pre && m == m@pre && u == u@pre && v == v@pre &&
      color == color@pre && adj == adj@pre && q == q@pre &&
      0 <= n && n <= 2147483647 && n*n <= 2147483647 &&
      0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,us,vs) &&
      0 <= s && s < n && MatrixPrefix(n,us,vs,a,m) &&
      ColoringState(n,us,vs,c,ok) && ColoredPrefix(c,s) &&
      0 <= c[s] && QueueVertices(n,c,queue,t) &&
      1 <= h && h <= t && t <= n && 0 <= y && y < n && t < n && c[y] < 0 && a[x*n+y] != 0 &&
      x == queue[h-1] && 0 <= x && x < n && 0 <= c[x] &&
      0 <= x*n && x*n <= n*n-n &&
      ScanningClosed(n,us,vs,c,queue,ok,h,t,x,y) &&
      IntArray::full(u,m,us) * IntArray::full(v,m,vs) *
      IntArray::full(adj,n*n,a) * IntArray::full(color,n,c) *
      IntArray::seg(q,0,t,queue) * IntArray::undef_seg(q,t,n)
    */
                    color[y] = 1 - color[x];
                    { q[t] = y; t++; }
                } else if (color[y] == color[x]) {
                    ok = 0;
                }
                }
            }
        }
        /*@ Assert
      exists (a : list Z) (c : list Z),
      n == n@pre && m == m@pre && u == u@pre && v == v@pre &&
      color == color@pre && adj == adj@pre && q == q@pre &&
      0 <= n && n <= 2147483647 && n*n <= 2147483647 &&
      0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,us,vs) &&
      0 <= h && h == t && t <= n &&
      0 <= s && s <= n && MatrixPrefix(n,us,vs,a,m) &&
      ColoringState(n,us,vs,c,ok) && ColoredPrefix(c,s+1) &&
      AllColoredClosed(n,us,vs,c,ok) &&
      IntArray::full(u,m,us) * IntArray::full(v,m,vs) *
      IntArray::full(adj,n*n,a) * IntArray::full(color,n,c) *
      IntArray::undef_full(q,n)
        */
        }
    }
    return ok;
}
