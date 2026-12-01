/*@ Extern Coq (Inputs : Z -> list Z -> list Z -> Prop)
 (BipartiteAnswer : Z -> list Z -> list Z -> list Z -> Z -> Prop) */
/*@ Import Coq Require Import PVbenchAlgoVeri.AlgoVeri.bipartite_check.rocq.spec_lib */
/*@ Extern Coq (Zeros : Z -> list Z) (Unseen : Z -> list Z) (EmptyInts : list Z)
 (MatrixBuilt : Z -> list Z -> list Z -> Z -> list Z -> Prop)
 (OuterState : Z -> list Z -> list Z -> Z -> Z -> list Z -> list Z -> Prop)
 (LoopState : Z -> list Z -> list Z -> Z -> Z -> list Z -> Z -> Z -> list Z -> list Z -> list Z -> Prop)
 (RowState : Z -> list Z -> list Z -> Z -> Z -> list Z -> Z -> Z -> Z -> Z -> list Z -> list Z -> list Z -> Prop)
 (Paint : list Z -> Z -> Z -> list Z) (Opposite : list Z -> Z -> Z -> list Z) */

int algoveri_bipartite_check(int n, int m, int *u, int *v, int *color, int *adj, int *q)
/*@ With (us : list Z) (vs : list Z)
 Require 0 <= n && n <= 2147483647 && n*n <= 2147483647 && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,us,vs) &&
 IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::undef_full(color,n) * IntArray::undef_full(adj,n*n) * IntArray::undef_full(q,n)
 Ensure exists (colors : list Z) (matrix : list Z), BipartiteAnswer(n,us,vs,colors,__return) &&
 IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(color,n,colors) * IntArray::full(adj,n*n,matrix) * IntArray::undef_full(q,n) */
{
    /*@ Inv n == n@pre && m == m@pre && u == u@pre && v == v@pre && color == color@pre && adj == adj@pre && q == q@pre &&
 0 <= n && n <= 2147483647 && n*n <= 2147483647 && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,us,vs) && 0 <= i && i <= n*n && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(adj,i,Zeros(i)) * IntArray::undef_seg(adj,i,n*n) * IntArray::undef_full(color,n) * IntArray::undef_full(q,n) */
    for (int i = 0; i < n * n; i++) { adj[i] = 0; }
    /*@ Assert n == n@pre && m == m@pre && u == u@pre && v == v@pre && color == color@pre && adj == adj@pre && q == q@pre &&
 0 <= n && n <= 2147483647 && n*n <= 2147483647 && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,us,vs) && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(adj,n*n,Zeros(n*n)) * IntArray::undef_full(color,n) * IntArray::undef_full(q,n) */
    /*@ Inv n == n@pre && m == m@pre && u == u@pre && v == v@pre && color == color@pre && adj == adj@pre && q == q@pre &&
 0 <= n && n <= 2147483647 && n*n <= 2147483647 && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,us,vs) && 0 <= i && i <= n && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(adj,n*n,Zeros(n*n)) * IntArray::full(color,i,Unseen(i)) * IntArray::undef_seg(color,i,n) * IntArray::undef_full(q,n) */
    for (int i = 0; i < n; i++) { color[i] = -1; }
    /*@ Assert n == n@pre && m == m@pre && u == u@pre && v == v@pre && color == color@pre && adj == adj@pre && q == q@pre &&
 0 <= n && n <= 2147483647 && n*n <= 2147483647 && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,us,vs) && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(adj,n*n,Zeros(n*n)) * IntArray::full(color,n,Unseen(n)) * IntArray::undef_full(q,n) */
    /*@ Inv exists (matrix : list Z), n == n@pre && m == m@pre && u == u@pre && v == v@pre && color == color@pre && adj == adj@pre && q == q@pre &&
 0 <= n && n <= 2147483647 && n*n <= 2147483647 && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,us,vs) && 0 <= i && i <= m && MatrixBuilt(n,us,vs,i,matrix) && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(adj,n*n,matrix) * IntArray::full(color,n,Unseen(n)) * IntArray::undef_full(q,n) */
    for (int i = 0; i < m; i++) {
        /*@ Given matrix */
        /*@ Assert n == n@pre && m == m@pre && u == u@pre && v == v@pre && color == color@pre && adj == adj@pre && q == q@pre &&
 0 <= n && n <= 2147483647 && n*n <= 2147483647 && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,us,vs) && 0 <= i && i < m && MatrixBuilt(n,us,vs,i,matrix) && 0 <= Znth(i,us,0) && Znth(i,us,0) < n && 0 <= Znth(i,vs,0) && Znth(i,vs,0) < n && 0 <= Znth(i,us,0)*n+Znth(i,vs,0) && Znth(i,us,0)*n+Znth(i,vs,0) < n*n && 0 <= Znth(i,vs,0)*n+Znth(i,us,0) && Znth(i,vs,0)*n+Znth(i,us,0) < n*n && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(adj,n*n,matrix) * IntArray::full(color,n,Unseen(n)) * IntArray::undef_full(q,n) */
        adj[u[i] * n + v[i]] = 1;
        /*@ Assert n == n@pre && m == m@pre && u == u@pre && v == v@pre && color == color@pre && adj == adj@pre && q == q@pre &&
 0 <= n && n <= 2147483647 && n*n <= 2147483647 && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,us,vs) && 0 <= i && i < m && MatrixBuilt(n,us,vs,i,matrix) && 0 <= Znth(i,us,0) && Znth(i,us,0) < n && 0 <= Znth(i,vs,0) && Znth(i,vs,0) < n && 0 <= Znth(i,us,0)*n+Znth(i,vs,0) && Znth(i,us,0)*n+Znth(i,vs,0) < n*n && 0 <= Znth(i,vs,0)*n+Znth(i,us,0) && Znth(i,vs,0)*n+Znth(i,us,0) < n*n && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(adj,n*n,replace_Znth(Znth(i,us,0)*n+Znth(i,vs,0),1,matrix)) * IntArray::full(color,n,Unseen(n)) * IntArray::undef_full(q,n) */
        adj[v[i] * n + u[i]] = 1;
    }
    /*@ Assert exists (matrix : list Z), n == n@pre && m == m@pre && u == u@pre && v == v@pre && color == color@pre && adj == adj@pre && q == q@pre &&
 0 <= n && n <= 2147483647 && n*n <= 2147483647 && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,us,vs) && MatrixBuilt(n,us,vs,m,matrix) && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(adj,n*n,matrix) * IntArray::full(color,n,Unseen(n)) * IntArray::undef_full(q,n) */
    /*@ Given matrix */
    int ok = 1;
    /*@ Inv exists (colors : list Z), n == n@pre && m == m@pre && u == u@pre && v == v@pre && color == color@pre && adj == adj@pre && q == q@pre &&
 0 <= n && n <= 2147483647 && n*n <= 2147483647 && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,us,vs) && 0 <= s && s <= n && 0 <= ok && ok <= 1 && OuterState(n,us,vs,s,ok,colors,matrix) && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(adj,n*n,matrix) * IntArray::full(color,n,colors) * IntArray::undef_full(q,n) */
    for (int s = 0; s < n; s++) {
        /*@ Assert exists (base_ok : Z) (base_colors : list Z), n == n@pre && m == m@pre && u == u@pre && v == v@pre && color == color@pre && adj == adj@pre && q == q@pre &&
 0 <= n && n <= 2147483647 && n*n <= 2147483647 && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,us,vs) && 0 <= s && s < n && 0 <= base_ok && base_ok <= 1 && ok == base_ok && OuterState(n,us,vs,s,base_ok,base_colors,matrix) && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(adj,n*n,matrix) * IntArray::full(color,n,base_colors) * IntArray::undef_full(q,n) */
        /*@ Given base_ok base_colors */
        if (color[s] < 0) {
        int h = 0, t = 0;
        /*@ Assert n == n@pre && m == m@pre && u == u@pre && v == v@pre && color == color@pre && adj == adj@pre && q == q@pre &&
 0 <= n && n <= 2147483647 && n*n <= 2147483647 && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,us,vs) && 0 <= s && s < n && 0 <= base_ok && base_ok <= 1 && OuterState(n,us,vs,s,base_ok,base_colors,matrix) && Znth(s,base_colors,0) < 0 && ok == base_ok && h == 0 && t == 0 && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(adj,n*n,matrix) * IntArray::full(color,n,base_colors) * IntArray::full(q,0,EmptyInts) * IntArray::undef_seg(q,0,n) */
        { q[t] = s; t++; }
        color[s] = 0;
        /*@ Inv exists (queue : list Z) (colors : list Z), n == n@pre && m == m@pre && u == u@pre && v == v@pre && color == color@pre && adj == adj@pre && q == q@pre &&
 0 <= n && n <= 2147483647 && n*n <= 2147483647 && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,us,vs) && 0 <= s && s < n && 0 <= base_ok && base_ok <= 1 && OuterState(n,us,vs,s,base_ok,base_colors,matrix) && Znth(s,base_colors,0) < 0 && 0 <= h && h <= t && t <= n && 0 <= ok && ok <= 1 && LoopState(n,us,vs,s,base_ok,base_colors,h,ok,queue,colors,matrix) && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(adj,n*n,matrix) * IntArray::full(color,n,colors) * IntArray::full(q,t,queue) * IntArray::undef_seg(q,t,n) */
        while (h < t) {
            int x = q[h]; h++;
            /*@ Assert exists (row_ok : Z) (row_queue : list Z) (row_colors : list Z), n == n@pre && m == m@pre && u == u@pre && v == v@pre && color == color@pre && adj == adj@pre && q == q@pre &&
 0 <= n && n <= 2147483647 && n*n <= 2147483647 && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,us,vs) && 0 <= s && s < n && 0 <= base_ok && base_ok <= 1 && OuterState(n,us,vs,s,base_ok,base_colors,matrix) && Znth(s,base_colors,0) < 0 && 1 <= h && h <= t && t <= n && 0 <= x && x < n && 0 <= ok && ok <= 1 && row_ok == ok && RowState(n,us,vs,s,base_ok,base_colors,h,x,0,row_ok,row_queue,row_colors,matrix) && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(adj,n*n,matrix) * IntArray::full(color,n,row_colors) * IntArray::full(q,t,row_queue) * IntArray::undef_seg(q,t,n) */
            /*@ Given row_ok row_queue row_colors */
            /*@ Inv exists (queue : list Z) (colors : list Z), n == n@pre && m == m@pre && u == u@pre && v == v@pre && color == color@pre && adj == adj@pre && q == q@pre &&
 0 <= n && n <= 2147483647 && n*n <= 2147483647 && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,us,vs) && 0 <= s && s < n && 0 <= base_ok && base_ok <= 1 && OuterState(n,us,vs,s,base_ok,base_colors,matrix) && Znth(s,base_colors,0) < 0 && 1 <= h && h <= t && t <= n && 0 <= x && x < n && 0 <= ok && ok <= 1 && 0 <= row_ok && row_ok <= 1 && RowState(n,us,vs,s,base_ok,base_colors,h,x,0,row_ok,row_queue,row_colors,matrix) && 0 <= y && y <= n && RowState(n,us,vs,s,base_ok,base_colors,h,x,y,ok,queue,colors,matrix) && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(adj,n*n,matrix) * IntArray::full(color,n,colors) * IntArray::full(q,t,queue) * IntArray::undef_seg(q,t,n) */
            for (int y = 0; y < n; y++) {
                /*@ Given queue colors */
                /*@ Assert n == n@pre && m == m@pre && u == u@pre && v == v@pre && color == color@pre && adj == adj@pre && q == q@pre &&
 0 <= n && n <= 2147483647 && n*n <= 2147483647 && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,us,vs) && 0 <= s && s < n && 0 <= base_ok && base_ok <= 1 && OuterState(n,us,vs,s,base_ok,base_colors,matrix) && Znth(s,base_colors,0) < 0 && 1 <= h && h <= t && t <= n && 0 <= x && x < n && 0 <= ok && ok <= 1 && 0 <= row_ok && row_ok <= 1 && RowState(n,us,vs,s,base_ok,base_colors,h,x,0,row_ok,row_queue,row_colors,matrix) && 0 <= y && y < n && RowState(n,us,vs,s,base_ok,base_colors,h,x,y,ok,queue,colors,matrix) && 0 <= x*n+y && x*n+y < n*n && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(adj,n*n,matrix) * IntArray::full(color,n,colors) * IntArray::full(q,t,queue) * IntArray::undef_seg(q,t,n) */
                if (adj[x * n + y]) {
                if (color[y] < 0) {
                    /*@ Assert n == n@pre && m == m@pre && u == u@pre && v == v@pre && color == color@pre && adj == adj@pre && q == q@pre &&
 0 <= n && n <= 2147483647 && n*n <= 2147483647 && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,us,vs) && 0 <= s && s < n && 0 <= base_ok && base_ok <= 1 && OuterState(n,us,vs,s,base_ok,base_colors,matrix) && Znth(s,base_colors,0) < 0 && 1 <= h && h <= t && t <= n && 0 <= x && x < n && 0 <= ok && ok <= 1 && 0 <= row_ok && row_ok <= 1 && RowState(n,us,vs,s,base_ok,base_colors,h,x,0,row_ok,row_queue,row_colors,matrix) && 0 <= y && y < n && RowState(n,us,vs,s,base_ok,base_colors,h,x,y,ok,queue,colors,matrix) && 0 <= x*n+y && x*n+y < n*n && x != y && t < n && 0 <= Znth(x,colors,0) && Znth(x,colors,0) <= 1 && Znth(y,colors,0) < 0 && Znth(x*n+y,matrix,0) != 0 && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(adj,n*n,matrix) * IntArray::full(color,n,colors) * IntArray::full(q,t,queue) * IntArray::undef_seg(q,t,n) */
                    color[y] = 1 - color[x];
                    { q[t] = y; t++; }
                } else if (color[y] == color[x]) {
                    ok = 0;
                }
                }
            }
        }
        /*@ Assert exists (done_colors : list Z), n == n@pre && m == m@pre && u == u@pre && v == v@pre && color == color@pre && adj == adj@pre && q == q@pre &&
 0 <= n && n <= 2147483647 && n*n <= 2147483647 && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,us,vs) && 0 <= s && s < n && 0 <= base_ok && base_ok <= 1 && OuterState(n,us,vs,s,base_ok,base_colors,matrix) && Znth(s,base_colors,0) < 0 && 0 <= h && h <= t && t <= n && 0 <= ok && ok <= 1 && OuterState(n,us,vs,s+1,ok,done_colors,matrix) && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(adj,n*n,matrix) * IntArray::full(color,n,done_colors) * IntArray::undef_full(q,n) */
        }
    }
    return ok;
}
