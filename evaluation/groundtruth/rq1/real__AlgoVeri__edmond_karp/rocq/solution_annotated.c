#include <stdbool.h>
#include <limits.h>
#include <stdint.h>
#include <stdlib.h>

/*@ Extern Coq (Inputs : Z -> Z -> Z -> list Z -> list Z -> list Z -> Prop)
 (Answer : Z -> Z -> Z -> list Z -> list Z -> list Z -> Z -> Prop) */
/*@ Import Coq Require Import PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq.spec_lib */
/*@ Extern Coq (Zeros : Z -> list Z) (Unseen : Z -> list Z)
 (BuildState : Z -> list Z -> list Z -> list Z -> Z -> list Z -> Prop)
 (OuterState : Z -> Z -> Z -> list Z -> list Z -> list Z -> list Z -> Z -> Prop)
 (SearchState : Z -> Z -> list Z -> list Z -> list Z -> Z -> Prop)
 (SearchSnapshot : Z -> Z -> list Z -> list Z -> list Z -> Prop)
 (RowState : Z -> Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Prop)
 (PushReady : Z -> Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Prop)
 (MinimumState : Z -> Z -> Z -> list Z -> list Z -> list Z -> Z -> Z -> Prop)
 (Ready : Z -> Z -> Z -> list Z -> list Z -> list Z -> Z -> Prop)
 (AugmentState : Z -> Z -> Z -> list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z -> Z -> Prop)
 (HalfState : Z -> Z -> Z -> list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z -> Z -> Prop)
*/
/*@ Import Coq Require Import PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq.helper_lib */
int64_t algoveri_edmond_karp(int n, int s, int t, int m, int *u, int *v, int *c)
/*@ With (us : list Z) (vs : list Z) (cs : list Z)
 Require 1 <= n && n <= 1000 && 0 <= s && s < n && 0 <= t && t < n && s != t &&
 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,s,t,us,vs,cs) &&
 IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs)
 Ensure Answer(n,s,t,us,vs,cs,__return) &&
 IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs) */
{
    // The task permits a 1000-vertex simple graph with 100000-capacity arcs.
    // Its total capacity need not fit in int, so retain the residual matrix
    // and accumulated value in int64_t rather than excluding valid inputs.
    int64_t *cap = calloc((size_t)n * (size_t)n, sizeof(int64_t));
    int64_t flow = 0;
/*@ Inv exists (ek_matrix_1 : list Z), n == n@pre && s == s@pre && t == t@pre && m == m@pre && u == u@pre && v == v@pre && c == c@pre && 1 <= n && n <= 1000 && 0 <= s && s < n && 0 <= t && t < n && s != t && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,s,t,us,vs,cs) && flow == 0 && 0 <= i && i <= m && BuildState(n,us,vs,cs,i,ek_matrix_1) && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs) * Int64Array::full(cap,n*n,ek_matrix_1) */
    for (int i = 0; i < m; i++) /*@ Assert exists (ek_matrix_2 : list Z), n == n@pre && s == s@pre && t == t@pre && m == m@pre && u == u@pre && v == v@pre && c == c@pre && 1 <= n && n <= 1000 && 0 <= s && s < n && 0 <= t && t < n && s != t && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,s,t,us,vs,cs) && flow == 0 && 0 <= i && i < m && 0 <= Znth(i,us,0) && Znth(i,us,0) < n && 0 <= Znth(i,vs,0) && Znth(i,vs,0) < n && 0 <= Znth(i,cs,0) && Znth(i,cs,0) <= 100000 && 0 <= Znth(i,us,0)*n+Znth(i,vs,0) && Znth(i,us,0)*n+Znth(i,vs,0) < n*n && BuildState(n,us,vs,cs,i,ek_matrix_2) && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs) * Int64Array::full(cap,n*n,ek_matrix_2) */
 cap[u[i] * n + v[i]] += c[i];
/*@ Assert exists (ek_base_3 : list Z), n == n@pre && s == s@pre && t == t@pre && m == m@pre && u == u@pre && v == v@pre && c == c@pre && 1 <= n && n <= 1000 && 0 <= s && s < n && 0 <= t && t < n && s != t && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,s,t,us,vs,cs) && 0 <= flow && flow <= 100000*n && OuterState(n,s,t,us,vs,cs,ek_base_3,flow) && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs) * Int64Array::full(cap,n*n,ek_base_3) */
/*@ Inv exists (ek_base_4 : list Z), n == n@pre && s == s@pre && t == t@pre && m == m@pre && u == u@pre && v == v@pre && c == c@pre && 1 <= n && n <= 1000 && 0 <= s && s < n && 0 <= t && t < n && s != t && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,s,t,us,vs,cs) && 0 <= flow && flow <= 100000*n && OuterState(n,s,t,us,vs,cs,ek_base_4,flow) && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs) * Int64Array::full(cap,n*n,ek_base_4) */
    while (1) {
/*@ Given ek_base_4 */
        int *par = malloc(n * sizeof(int)) /*@ where count=n */;
        int *q = malloc(n * sizeof(int)) /*@ where count=n */;
/*@ Inv n == n@pre && s == s@pre && t == t@pre && m == m@pre && u == u@pre && v == v@pre && c == c@pre && 1 <= n && n <= 1000 && 0 <= s && s < n && 0 <= t && t < n && s != t && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,s,t,us,vs,cs) && 0 <= flow && flow <= 100000*n && OuterState(n,s,t,us,vs,cs,ek_base_4,flow) && 0 <= i && i <= n && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs) * Int64Array::full(cap,n*n,ek_base_4) * IntArray::full(par,i,Unseen(i)) * IntArray::undef_seg(par,i,n) * IntArray::undef_full(q,n) */
        for (int i = 0; i < n; i++) par[i] = -1;
        int h = 0, qt = 0;
/*@ Assert n == n@pre && s == s@pre && t == t@pre && m == m@pre && u == u@pre && v == v@pre && c == c@pre && 1 <= n && n <= 1000 && 0 <= s && s < n && 0 <= t && t < n && s != t && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,s,t,us,vs,cs) && 0 <= flow && flow <= 100000*n && OuterState(n,s,t,us,vs,cs,ek_base_4,flow) && h == 0 && qt == 0 && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs) * Int64Array::full(cap,n*n,ek_base_4) * IntArray::full(par,n,Unseen(n)) * IntArray::full(q,0,nil) * IntArray::undef_seg(q,0,n) */
        q[qt] = s;
        qt++;
        par[s] = s;
/*@ Inv exists (ek_parents_5 : list Z) (ek_queue_6 : list Z), n == n@pre && s == s@pre && t == t@pre && m == m@pre && u == u@pre && v == v@pre && c == c@pre && 1 <= n && n <= 1000 && 0 <= s && s < n && 0 <= t && t < n && s != t && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,s,t,us,vs,cs) && 0 <= flow && flow <= 100000*n && OuterState(n,s,t,us,vs,cs,ek_base_4,flow) && 0 <= qt && qt <= n && 0 <= h && h <= qt && SearchState(n,s,ek_base_4,ek_parents_5,ek_queue_6,h) && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs) * Int64Array::full(cap,n*n,ek_base_4) * IntArray::full(par,n,ek_parents_5) * IntArray::full(q,qt,ek_queue_6) * IntArray::undef_seg(q,qt,n) */
        while (h < qt && par[t] < 0) {
/*@ Given ek_parents_5 ek_queue_6 */
/*@ Assert n == n@pre && s == s@pre && t == t@pre && m == m@pre && u == u@pre && v == v@pre && c == c@pre && 1 <= n && n <= 1000 && 0 <= s && s < n && 0 <= t && t < n && s != t && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,s,t,us,vs,cs) && 0 <= flow && flow <= 100000*n && OuterState(n,s,t,us,vs,cs,ek_base_4,flow) && 0 <= qt && qt <= n && 0 <= h && h <= qt && h < qt && SearchState(n,s,ek_base_4,ek_parents_5,ek_queue_6,h) && 0 <= Znth(h,ek_queue_6,0) && Znth(h,ek_queue_6,0) < n && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs) * Int64Array::full(cap,n*n,ek_base_4) * IntArray::full(par,n,ek_parents_5) * IntArray::full(q,qt,ek_queue_6) * IntArray::undef_seg(q,qt,n) */
            int x = q[h];
            h++;
/*@ Inv exists (ek_parents_7 : list Z) (ek_queue_8 : list Z), n == n@pre && s == s@pre && t == t@pre && m == m@pre && u == u@pre && v == v@pre && c == c@pre && 1 <= n && n <= 1000 && 0 <= s && s < n && 0 <= t && t < n && s != t && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,s,t,us,vs,cs) && 0 <= flow && flow <= 100000*n && OuterState(n,s,t,us,vs,cs,ek_base_4,flow) && 0 <= qt && qt <= n && 0 <= h && h <= qt && 1 <= h && 0 <= x && x < n && 0 <= x*n && x*n+n <= n*n && 0 <= y && y <= n && RowState(n,s,ek_base_4,ek_parents_7,ek_queue_8,h,x,y) && SearchSnapshot(n,s,ek_base_4,ek_parents_5,ek_queue_6) && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs) * Int64Array::full(cap,n*n,ek_base_4) * IntArray::full(par,n,ek_parents_7) * IntArray::full(q,qt,ek_queue_8) * IntArray::undef_seg(q,qt,n) */
            for (int y = 0; y < n; y++) if (par[y] < 0 && cap[x * n + y] > 0) {
/*@ Given ek_parents_7 ek_queue_8 */
                par[y] = x;
/*@ Assert exists (ek_parents_9 : list Z) (ek_queue_10 : list Z), n == n@pre && s == s@pre && t == t@pre && m == m@pre && u == u@pre && v == v@pre && c == c@pre && 1 <= n && n <= 1000 && 0 <= s && s < n && 0 <= t && t < n && s != t && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,s,t,us,vs,cs) && 0 <= flow && flow <= 100000*n && OuterState(n,s,t,us,vs,cs,ek_base_4,flow) && 0 <= qt && qt <= n && 0 <= h && h <= qt && qt < n && 1 <= h && 0 <= x && x < n && 0 <= x*n && x*n+n <= n*n && 0 <= y && y < n && PushReady(n,s,ek_base_4,ek_parents_9,ek_queue_10,h,x,y) && SearchSnapshot(n,s,ek_base_4,ek_parents_5,ek_queue_6) && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs) * Int64Array::full(cap,n*n,ek_base_4) * IntArray::full(par,n,ek_parents_9) * IntArray::full(q,qt,ek_queue_10) * IntArray::undef_seg(q,qt,n) */
/*@ Given ek_parents_9 ek_queue_10 */
                q[qt] = y;
                qt++;
            }
        }
/*@ Assert exists (ek_parents_11 : list Z) (ek_queue_12 : list Z), n == n@pre && s == s@pre && t == t@pre && m == m@pre && u == u@pre && v == v@pre && c == c@pre && 1 <= n && n <= 1000 && 0 <= s && s < n && 0 <= t && t < n && s != t && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,s,t,us,vs,cs) && 0 <= flow && flow <= 100000*n && OuterState(n,s,t,us,vs,cs,ek_base_4,flow) && 0 <= qt && qt <= n && 0 <= h && h <= qt && SearchState(n,s,ek_base_4,ek_parents_11,ek_queue_12,h) && (h == qt || 0 <= Znth(t,ek_parents_11,-1)) && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs) * Int64Array::full(cap,n*n,ek_base_4) * IntArray::full(par,n,ek_parents_11) * IntArray::full(q,qt,ek_queue_12) * IntArray::undef_seg(q,qt,n) */
/*@ Given ek_parents_11 ek_queue_12 */
        if (par[t] < 0) {
/*@ Assert n == n@pre && s == s@pre && t == t@pre && m == m@pre && u == u@pre && v == v@pre && c == c@pre && 1 <= n && n <= 1000 && 0 <= s && s < n && 0 <= t && t < n && s != t && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,s,t,us,vs,cs) && 0 <= qt && qt <= n && 0 <= h && h <= qt && Answer(n,s,t,us,vs,cs,flow) && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs) * Freeable(cap,n*n,8) * Freeable(par,n,4) * Freeable(q,n,4) */
            free(par) /*@ where count=n, width=4 */;
            free(q) /*@ where count=n, width=4 */;
            break;
        }
        int64_t aug = INT64_MAX;
/*@ Inv n == n@pre && s == s@pre && t == t@pre && m == m@pre && u == u@pre && v == v@pre && c == c@pre && 1 <= n && n <= 1000 && 0 <= s && s < n && 0 <= t && t < n && s != t && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,s,t,us,vs,cs) && 0 <= flow && flow <= 100000*n && OuterState(n,s,t,us,vs,cs,ek_base_4,flow) && 0 <= qt && qt <= n && 0 <= h && h <= qt && 0 <= y && y < n && -1 <= aug && aug <= 9223372036854775807 && MinimumState(n,s,t,ek_base_4,ek_parents_11,ek_queue_12,y,aug) && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs) * Int64Array::full(cap,n*n,ek_base_4) * IntArray::full(par,n,ek_parents_11) * IntArray::full(q,qt,ek_queue_12) * IntArray::undef_seg(q,qt,n) */
        for (int y = t; y != s; y = par[y]) /*@ Assert n == n@pre && s == s@pre && t == t@pre && m == m@pre && u == u@pre && v == v@pre && c == c@pre && 1 <= n && n <= 1000 && 0 <= s && s < n && 0 <= t && t < n && s != t && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,s,t,us,vs,cs) && 0 <= flow && flow <= 100000*n && OuterState(n,s,t,us,vs,cs,ek_base_4,flow) && 0 <= qt && qt <= n && 0 <= h && h <= qt && -1 <= aug && aug <= 9223372036854775807 && MinimumState(n,s,t,ek_base_4,ek_parents_11,ek_queue_12,y,aug) && 0 <= y && y < n && 0 <= Znth(y,ek_parents_11,-1) && Znth(y,ek_parents_11,-1) < n && 0 <= Znth(y,ek_parents_11,-1)*n+y && Znth(y,ek_parents_11,-1)*n+y < n*n && y != s && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs) * Int64Array::full(cap,n*n,ek_base_4) * IntArray::full(par,n,ek_parents_11) * IntArray::full(q,qt,ek_queue_12) * IntArray::undef_seg(q,qt,n) */
 if (cap[par[y] * n + y] < aug) aug = cap[par[y] * n + y];
/*@ Assert n == n@pre && s == s@pre && t == t@pre && m == m@pre && u == u@pre && v == v@pre && c == c@pre && 1 <= n && n <= 1000 && 0 <= s && s < n && 0 <= t && t < n && s != t && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,s,t,us,vs,cs) && 0 <= flow && flow <= 100000*n && OuterState(n,s,t,us,vs,cs,ek_base_4,flow) && 0 <= qt && qt <= n && 0 <= h && h <= qt && 1 <= aug && aug <= 200000 && Ready(n,s,t,ek_base_4,ek_parents_11,ek_queue_12,aug) && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs) * Int64Array::full(cap,n*n,ek_base_4) * IntArray::full(par,n,ek_parents_11) * IntArray::full(q,qt,ek_queue_12) * IntArray::undef_seg(q,qt,n) */
/*@ Inv exists (ek_current_13 : list Z), n == n@pre && s == s@pre && t == t@pre && m == m@pre && u == u@pre && v == v@pre && c == c@pre && 1 <= n && n <= 1000 && 0 <= s && s < n && 0 <= t && t < n && s != t && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,s,t,us,vs,cs) && 0 <= flow && flow <= 100000*n && OuterState(n,s,t,us,vs,cs,ek_base_4,flow) && 0 <= qt && qt <= n && 0 <= h && h <= qt && 0 <= y && y < n && 1 <= aug && aug <= 200000 && AugmentState(n,s,t,us,vs,cs,ek_base_4,ek_parents_11,ek_queue_12,flow,aug,ek_current_13,y) && Ready(n,s,t,ek_base_4,ek_parents_11,ek_queue_12,aug) && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs) * Int64Array::full(cap,n*n,ek_current_13) * IntArray::full(par,n,ek_parents_11) * IntArray::full(q,qt,ek_queue_12) * IntArray::undef_seg(q,qt,n) */
        for (int y = t; y != s; y = par[y]) {
/*@ Given ek_current_13 */
/*@ Assert n == n@pre && s == s@pre && t == t@pre && m == m@pre && u == u@pre && v == v@pre && c == c@pre && 1 <= n && n <= 1000 && 0 <= s && s < n && 0 <= t && t < n && s != t && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,s,t,us,vs,cs) && 0 <= flow && flow <= 100000*n && OuterState(n,s,t,us,vs,cs,ek_base_4,flow) && 0 <= qt && qt <= n && 0 <= h && h <= qt && 1 <= aug && aug <= 200000 && 0 <= y && y < n && 0 <= Znth(y,ek_parents_11,-1) && Znth(y,ek_parents_11,-1) < n && Znth(y,ek_parents_11,-1) != y && 0 <= Znth(y,ek_parents_11,-1)*n+y && Znth(y,ek_parents_11,-1)*n+y < n*n && 0 <= y*n+Znth(y,ek_parents_11,-1) && y*n+Znth(y,ek_parents_11,-1) < n*n && AugmentState(n,s,t,us,vs,cs,ek_base_4,ek_parents_11,ek_queue_12,flow,aug,ek_current_13,y) && Ready(n,s,t,ek_base_4,ek_parents_11,ek_queue_12,aug) && y != s && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs) * Int64Array::full(cap,n*n,ek_current_13) * IntArray::full(par,n,ek_parents_11) * IntArray::full(q,qt,ek_queue_12) * IntArray::undef_seg(q,qt,n) */
            cap[par[y] * n + y] -= aug;
/*@ Assert exists (ek_current_14 : list Z), n == n@pre && s == s@pre && t == t@pre && m == m@pre && u == u@pre && v == v@pre && c == c@pre && 1 <= n && n <= 1000 && 0 <= s && s < n && 0 <= t && t < n && s != t && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,s,t,us,vs,cs) && 0 <= flow && flow <= 100000*n && OuterState(n,s,t,us,vs,cs,ek_base_4,flow) && 0 <= qt && qt <= n && 0 <= h && h <= qt && 1 <= aug && aug <= 200000 && HalfState(n,s,t,us,vs,cs,ek_base_4,ek_parents_11,ek_queue_12,flow,aug,ek_current_14,y) && 0 <= y && y < n && 0 <= Znth(y,ek_parents_11,-1) && Znth(y,ek_parents_11,-1) < n && 0 <= y*n+Znth(y,ek_parents_11,-1) && y*n+Znth(y,ek_parents_11,-1) < n*n && Ready(n,s,t,ek_base_4,ek_parents_11,ek_queue_12,aug) && y != s && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs) * Int64Array::full(cap,n*n,ek_current_14) * IntArray::full(par,n,ek_parents_11) * IntArray::full(q,qt,ek_queue_12) * IntArray::undef_seg(q,qt,n) */
/*@ Given ek_current_14 */
            cap[y * n + par[y]] += aug;
        }
/*@ Assert exists (ek_current_15 : list Z), n == n@pre && s == s@pre && t == t@pre && m == m@pre && u == u@pre && v == v@pre && c == c@pre && 1 <= n && n <= 1000 && 0 <= s && s < n && 0 <= t && t < n && s != t && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,s,t,us,vs,cs) && 0 <= qt && qt <= n && 0 <= h && h <= qt && 1 <= aug && aug <= 200000 && 0 <= flow && flow <= 100000*n && 0 <= flow+aug && flow+aug <= 100000*n && OuterState(n,s,t,us,vs,cs,ek_current_15,flow+aug) && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs) * Int64Array::full(cap,n*n,ek_current_15) * IntArray::full(par,n,ek_parents_11) * IntArray::full(q,qt,ek_queue_12) * IntArray::undef_seg(q,qt,n) */
/*@ Given ek_current_15 */
        flow += aug;
/*@ Assert n == n@pre && s == s@pre && t == t@pre && m == m@pre && u == u@pre && v == v@pre && c == c@pre && 1 <= n && n <= 1000 && 0 <= s && s < n && 0 <= t && t < n && s != t && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,s,t,us,vs,cs) && 0 <= qt && qt <= n && 0 <= h && h <= qt && 1 <= aug && aug <= 200000 && 0 <= flow && flow <= 100000*n && OuterState(n,s,t,us,vs,cs,ek_current_15,flow) && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs) * Int64Array::full(cap,n*n,ek_current_15) * Freeable(par,n,4) * Freeable(q,n,4) */
        free(par) /*@ where count=n, width=4 */;
        free(q) /*@ where count=n, width=4 */;
    }
/*@ Assert n == n@pre && s == s@pre && t == t@pre && m == m@pre && u == u@pre && v == v@pre && c == c@pre && 1 <= n && n <= 1000 && 0 <= s && s < n && 0 <= t && t < n && s != t && 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,s,t,us,vs,cs) && Answer(n,s,t,us,vs,cs,flow) && IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs) * Freeable(cap,n*n,8) */
    free(cap) /*@ where count=n*n, width=8 */;
    return flow;
}
