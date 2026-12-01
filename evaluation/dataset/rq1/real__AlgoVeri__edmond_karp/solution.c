#include <stdbool.h>
#include <limits.h>
#include <stdint.h>
#include <stdlib.h>

/*@ Extern Coq (Inputs : Z -> Z -> Z -> list Z -> list Z -> list Z -> Prop)
 (Answer : Z -> Z -> Z -> list Z -> list Z -> list Z -> Z -> Prop) */
/*@ Import Coq Require Import PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq.spec_lib */

/*@ Extern Coq
 (MinusOnes : Z -> list Z)
 (CapacityPrefix : Z -> list Z -> list Z -> list Z -> Z -> list Z -> Prop)
 (ResidualFlow : Z -> Z -> Z -> list Z -> list Z -> list Z -> list Z -> Z -> Prop)
 (BfsState : Z -> Z -> list Z -> list Z -> list Z -> Z -> Z -> Prop)
 (BfsScan : Z -> Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Prop)
 (BottleneckState : Z -> Z -> Z -> list Z -> list Z -> Z -> Z -> Prop)
 (AugmentState : Z -> Z -> Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Prop)
 */
/*@ Import Coq Require Import PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq.annotation_states */

int64_t algoveri_edmond_karp(int n, int s, int t, int m, int *u, int *v, int *c)
/*@ With (us : list Z) (vs : list Z) (cs : list Z)
 Require 1 <= n && n <= 1000 && 0 <= s && s < n && 0 <= t && t < n && s != t &&
 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(n,s,t,us,vs,cs) &&
 IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs)
 Ensure Answer(n,s,t,us,vs,cs,__return) &&
 IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs) */
{

    int64_t *cap = calloc((size_t)n * (size_t)n, sizeof(int64_t));
    int64_t flow = 0;
    /*@ Inv Assert
      exists rs,
      n == n@pre && s == s@pre && t == t@pre && m == m@pre &&
      u == u@pre && v == v@pre && c == c@pre &&
      1 <= n && n <= 1000 && 0 <= s && s < n &&
      0 <= t && t < n && s != t &&
      0 <= m && m <= 2147483647 && m == Zlength(us) &&
      Inputs(n,s,t,us,vs,cs) && flow == 0 && 0 <= i && i <= m &&
      CapacityPrefix(n,us,vs,cs,i,rs) &&
      0 <= us[i] && us[i] < n &&
      0 <= vs[i] && vs[i] < n &&
      0 <= us[i]*n+vs[i] && us[i]*n+vs[i] < n*n &&
      IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs) * Int64Array::full(cap,n*n,rs) */
    for (int i = 0; i < m; i++) cap[u[i] * n + v[i]] += c[i];
    /*@ Inv Assert
      exists rs,
      n == n@pre && s == s@pre && t == t@pre && m == m@pre &&
      u == u@pre && v == v@pre && c == c@pre &&
      1 <= n && n <= 1000 && 0 <= s && s < n &&
      0 <= t && t < n && s != t &&
      0 <= m && m <= 2147483647 && m == Zlength(us) &&
      Inputs(n,s,t,us,vs,cs) &&
      ResidualFlow(n,s,t,us,vs,cs,rs,flow) &&
      IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs) * Int64Array::full(cap,n*n,rs) */
    while (1) {
        int *par = malloc(n * sizeof(int)) /*@ where count = n */;
        int *q = malloc(n * sizeof(int)) /*@ where count = n */;
        /*@ Inv Assert
      exists rs,
      n == n@pre && s == s@pre && t == t@pre && m == m@pre &&
      u == u@pre && v == v@pre && c == c@pre &&
      1 <= n && n <= 1000 && 0 <= s && s < n &&
      0 <= t && t < n && s != t &&
      0 <= m && m <= 2147483647 && m == Zlength(us) &&
      Inputs(n,s,t,us,vs,cs) && ResidualFlow(n,s,t,us,vs,cs,rs,flow) && 0 <= i && i <= n &&
      IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs) * Int64Array::full(cap,n*n,rs) *
      IntArray::seg(par,0,i,MinusOnes(i)) * IntArray::undef_seg(par,i,n) *
      IntArray::undef_full(q,n) */
    for (int i = 0; i < n; i++) par[i] = -1;
        int h = 0, qt = 0;
        q[qt] = s;
        qt++;
        par[s] = s;
        /*@ Inv Assert
      exists rs ps qs,
      n == n@pre && s == s@pre && t == t@pre && m == m@pre &&
      u == u@pre && v == v@pre && c == c@pre &&
      1 <= n && n <= 1000 && 0 <= s && s < n &&
      0 <= t && t < n && s != t &&
      0 <= m && m <= 2147483647 && m == Zlength(us) &&
      Inputs(n,s,t,us,vs,cs) && ResidualFlow(n,s,t,us,vs,cs,rs,flow) &&
      BfsState(n,s,rs,ps,qs,h,qt) &&
      0 <= qs[h] && qs[h] < n &&
      0 <= h && h <= qt && qt <= n &&
      IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs) * Int64Array::full(cap,n*n,rs) * IntArray::full(par,n,ps) * IntArray::seg(q,0,qt,qs) * IntArray::undef_seg(q,qt,n) */
    while (h < qt && par[t] < 0) {
            int x = q[h];
            h++;
            /*@ Inv Assert
      exists rs ps qs,
      n == n@pre && s == s@pre && t == t@pre && m == m@pre &&
      u == u@pre && v == v@pre && c == c@pre &&
      1 <= n && n <= 1000 && 0 <= s && s < n &&
      0 <= t && t < n && s != t &&
      0 <= m && m <= 2147483647 && m == Zlength(us) &&
      Inputs(n,s,t,us,vs,cs) && ResidualFlow(n,s,t,us,vs,cs,rs,flow) &&
      BfsScan(n,s,rs,ps,qs,h,qt,x,y) &&
      (ps[y] < 0 => qt < n) &&
      (y < n => 0 <= x*n+y && x*n+y < n*n) &&
      1 <= h && h <= qt && qt <= n &&
      0 <= x && x < n && 0 <= y && y <= n &&
      IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs) * Int64Array::full(cap,n*n,rs) * IntArray::full(par,n,ps) * IntArray::seg(q,0,qt,qs) * IntArray::undef_seg(q,qt,n) */
    for (int y = 0; y < n; y++) if (par[y] < 0 && cap[x * n + y] > 0) {
                par[y] = x;
                q[qt] = y;
                qt++;
            }
        }
        if (par[t] < 0) {
            /*@ Assert
      exists rs,
      n == n@pre && s == s@pre && t == t@pre && m == m@pre &&
      u == u@pre && v == v@pre && c == c@pre &&
      1 <= n && n <= 1000 && 0 <= s && s < n &&
      0 <= t && t < n && s != t &&
      0 <= m && m <= 2147483647 && m == Zlength(us) &&
      Inputs(n,s,t,us,vs,cs) && 0 <= h && h <= qt && qt <= n &&
      Answer(n,s,t,us,vs,cs,flow) &&
      IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs) * Int64Array::full(cap,n*n,rs) *
      Freeable(par,n,4) * Freeable(q,n,4) */
    free(par);
            free(q);
            break;
        }
        /* The discovered parent chain supplies a positive residual path. */
        /*@ Assert
      exists rs ps,
      n == n@pre && s == s@pre && t == t@pre && m == m@pre &&
      u == u@pre && v == v@pre && c == c@pre &&
      1 <= n && n <= 1000 && 0 <= s && s < n &&
      0 <= t && t < n && s != t &&
      0 <= m && m <= 2147483647 && m == Zlength(us) &&
      Inputs(n,s,t,us,vs,cs) && 0 <= h && h <= qt && qt <= n && ResidualFlow(n,s,t,us,vs,cs,rs,flow) &&
      BottleneckState(n,s,t,rs,ps,t,9223372036854775807) &&
      IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs) * Int64Array::full(cap,n*n,rs) * IntArray::full(par,n,ps) * IntArray::undef_full(q,n) */
    int64_t aug = INT64_MAX;
        /*@ Inv Assert
      exists rs ps,
      n == n@pre && s == s@pre && t == t@pre && m == m@pre &&
      u == u@pre && v == v@pre && c == c@pre &&
      1 <= n && n <= 1000 && 0 <= s && s < n &&
      0 <= t && t < n && s != t &&
      0 <= m && m <= 2147483647 && m == Zlength(us) &&
      Inputs(n,s,t,us,vs,cs) && 0 <= h && h <= qt && qt <= n && ResidualFlow(n,s,t,us,vs,cs,rs,flow) &&
      0 <= y && y < n && 0 < aug && aug <= 9223372036854775807 &&
      BottleneckState(n,s,t,rs,ps,y,aug) &&
      0 <= ps[y] && ps[y] < n &&
      0 <= ps[y]*n+y && ps[y]*n+y < n*n &&
      0 <= y*n+ps[y] && y*n+ps[y] < n*n &&
      IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs) * Int64Array::full(cap,n*n,rs) * IntArray::full(par,n,ps) * IntArray::undef_full(q,n) */
    for (int y = t; y != s; y = par[y]) if (cap[par[y] * n + y] < aug) aug = cap[par[y] * n + y];
        /*@ Inv Assert
      exists rs ps,
      n == n@pre && s == s@pre && t == t@pre && m == m@pre &&
      u == u@pre && v == v@pre && c == c@pre &&
      1 <= n && n <= 1000 && 0 <= s && s < n &&
      0 <= t && t < n && s != t &&
      0 <= m && m <= 2147483647 && m == Zlength(us) &&
      Inputs(n,s,t,us,vs,cs) && 0 <= h && h <= qt && qt <= n &&
      0 <= flow && flow <= 100000000000 &&
      0 <= y && y < n && 0 < aug && aug <= 200000 &&
      AugmentState(n,s,t,us,vs,cs,rs,ps,flow,y,aug) &&
      0 <= ps[y] && ps[y] < n &&
      0 <= ps[y]*n+y && ps[y]*n+y < n*n &&
      0 <= y*n+ps[y] && y*n+ps[y] < n*n &&
      IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs) * Int64Array::full(cap,n*n,rs) * IntArray::full(par,n,ps) * IntArray::undef_full(q,n) */
    for (int y = t; y != s; y = par[y]) {
            cap[par[y] * n + y] -= aug;
            cap[y * n + par[y]] += aug;
        }
        /*@ Assert
      exists rs,
      n == n@pre && s == s@pre && t == t@pre && m == m@pre &&
      u == u@pre && v == v@pre && c == c@pre &&
      1 <= n && n <= 1000 && 0 <= s && s < n &&
      0 <= t && t < n && s != t &&
      0 <= m && m <= 2147483647 && m == Zlength(us) &&
      Inputs(n,s,t,us,vs,cs) && 0 <= h && h <= qt && qt <= n &&
      0 <= flow && 0 < aug && aug <= 200000 && flow + aug <= 100000000000 &&
      ResidualFlow(n,s,t,us,vs,cs,rs,flow+aug) &&
      IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs) * Int64Array::full(cap,n*n,rs) *
      Freeable(par,n,4) * Freeable(q,n,4) */
    flow += aug;
        free(par);
        free(q);
    }
    /*@ Assert
      n == n@pre && s == s@pre && t == t@pre && m == m@pre &&
      u == u@pre && v == v@pre && c == c@pre &&
      1 <= n && n <= 1000 && 0 <= s && s < n &&
      0 <= t && t < n && s != t &&
      0 <= m && m <= 2147483647 && m == Zlength(us) &&
      Inputs(n,s,t,us,vs,cs) && Answer(n,s,t,us,vs,cs,flow) &&
      IntArray::full(u,m,us) * IntArray::full(v,m,vs) * IntArray::full(c,m,cs) * Freeable(cap,n*n,8) */
    free(cap);
    return flow;
}
