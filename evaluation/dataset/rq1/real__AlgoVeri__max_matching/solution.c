#include <stdbool.h>
#include <stdlib.h>

/*@ Extern Coq (Inputs : Z -> Z -> list Z -> list Z -> Prop) (Answer : Z -> Z -> list Z -> list Z -> Z -> Prop) */
/*@ Import Coq Require Import PVbenchAlgoVeri.AlgoVeri.max_matching.rocq.operational */
/*@ Extern Coq
 (AdjPrefix : Z -> Z -> list Z -> list Z -> Z -> list Z -> Prop)
 (MatchOpt : Z -> Z -> list Z -> list Z -> list Z -> Z -> Prop)
 (Search : Z -> Z -> list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> Prop)
 (FlipState : Z -> Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Prop)
 (SearchOutcome : Z -> Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> Prop)
 (PartnerScan : list Z -> Z -> Z -> Z -> Prop)
 */
/*@ Import Coq Require Import PVbenchAlgoVeri.AlgoVeri.max_matching.rocq.annotation_predicates */

int algoveri_max_matching(int left_size, int right_size, int m, int *u, int *v)
/*@ With (us : list Z) (vs : list Z)
 Require 0 <= left_size && left_size <= 1000 && 0 <= right_size && right_size <= 1000 &&
 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(left_size,right_size,us,vs) &&
 IntArray::full(u,m,us) * IntArray::full(v,m,vs)
 Ensure Answer(left_size,right_size,us,vs,__return) &&
 IntArray::full(u,m,us) * IntArray::full(v,m,vs) */
{
    int *adj = calloc((size_t)left_size * (size_t)right_size, sizeof(int));
    int *match_r = malloc((size_t)right_size * sizeof(int)) /*@ where count = right_size */;
    /*@ Inv Assert
        exists a,
        left_size == left_size@pre && right_size == right_size@pre &&
        m == m@pre && u == u@pre && v == v@pre &&
        0 <= left_size && left_size <= 1000 &&
        0 <= right_size && right_size <= 1000 &&
        0 <= m && m <= 2147483647 && m == Zlength(us) &&
        m == Zlength(vs) && Inputs(left_size,right_size,us,vs) &&
        (forall (k : Z), (0 <= k && k < m) =>
          (0 <= Znth(k,us,0) && Znth(k,us,0) < left_size &&
           0 <= Znth(k,vs,0) && Znth(k,vs,0) < right_size)) &&
        0 <= i && i <= m &&
        AdjPrefix(left_size,right_size,us,vs,i,a) &&
        IntArray::full(adj,left_size * right_size,a) *
        IntArray::undef_full(match_r,right_size) *
        IntArray::full(u,m,us) * IntArray::full(v,m,vs)
    */
    for (int i = 0; i < m; i++) {
        /*@ Inputs(left_size,right_size,us,vs) && m == Zlength(us) &&
            0 <= i && i < m
            which implies
            Inputs(left_size,right_size,us,vs) && m == Zlength(us) &&
            0 <= i && i < m &&
            0 <= Znth(i,us,0) && Znth(i,us,0) < left_size &&
            0 <= Znth(i,vs,0) && Znth(i,vs,0) < right_size &&
            0 <= Znth(i,us,0) * right_size + Znth(i,vs,0) &&
            Znth(i,us,0) * right_size + Znth(i,vs,0) < left_size * right_size
        */
        adj[u[i] * right_size + v[i]] = 1;
    }
    /*@ Inv Assert
        exists a ms,
        left_size == left_size@pre && right_size == right_size@pre &&
        m == m@pre && u == u@pre && v == v@pre &&
        0 <= left_size && left_size <= 1000 &&
        0 <= right_size && right_size <= 1000 &&
        0 <= m && m <= 2147483647 && m == Zlength(us) &&
        m == Zlength(vs) && Inputs(left_size,right_size,us,vs) &&
        (forall (k : Z), (0 <= k && k < m) =>
          (0 <= Znth(k,us,0) && Znth(k,us,0) < left_size &&
           0 <= Znth(k,vs,0) && Znth(k,vs,0) < right_size)) &&
        AdjPrefix(left_size,right_size,us,vs,m,a) &&
        0 <= r && r <= right_size &&
        (forall (k : Z), (0 <= k && k < r) => Znth(k,ms,0) == -1) &&
        IntArray::full(adj,left_size * right_size,a) *
        IntArray::seg(match_r,0,r,ms) *
        IntArray::undef_seg(match_r,r,right_size) *
        IntArray::full(u,m,us) * IntArray::full(v,m,vs)
    */
    for (int r = 0; r < right_size; r++) match_r[r] = -1;
    int result = 0;
    /*@ Inv Assert
        exists a ms,
        left_size == left_size@pre && right_size == right_size@pre &&
        m == m@pre && u == u@pre && v == v@pre &&
        0 <= left_size && left_size <= 1000 &&
        0 <= right_size && right_size <= 1000 &&
        0 <= m && m <= 2147483647 && m == Zlength(us) &&
        m == Zlength(vs) && Inputs(left_size,right_size,us,vs) &&
        (forall (k : Z), (0 <= k && k < m) =>
          (0 <= Znth(k,us,0) && Znth(k,us,0) < left_size &&
           0 <= Znth(k,vs,0) && Znth(k,vs,0) < right_size)) &&
        AdjPrefix(left_size,right_size,us,vs,m,a) &&
        0 <= left && left <= left_size &&
        0 <= result && result <= left && result <= right_size &&
        MatchOpt(left,right_size,us,vs,ms,result) &&
        IntArray::full(adj,left_size * right_size,a) *
        IntArray::full(match_r,right_size,ms) *
        IntArray::full(u,m,us) * IntArray::full(v,m,vs)
    */
    for (int left = 0; left < left_size; left++) {
        int *seen = calloc((size_t)right_size, sizeof(int));
        int *stack_left = malloc((size_t)left_size * sizeof(int)) /*@ where count = left_size */;
        int *stack_next = malloc((size_t)left_size * sizeof(int)) /*@ where count = left_size */;
        int *parent_right = malloc((size_t)right_size * sizeof(int)) /*@ where count = right_size */;
        int top = 0, augment_right = -1;
        /*@ Inv Assert
            exists a ms pp,
            left_size == left_size@pre && right_size == right_size@pre &&
            m == m@pre && u == u@pre && v == v@pre &&
            0 <= left_size && left_size <= 1000 &&
            0 <= right_size && right_size <= 1000 &&
            0 <= m && m <= 2147483647 && m == Zlength(us) &&
            m == Zlength(vs) && Inputs(left_size,right_size,us,vs) &&
            (forall (k : Z), (0 <= k && k < m) =>
              (0 <= Znth(k,us,0) && Znth(k,us,0) < left_size &&
               0 <= Znth(k,vs,0) && Znth(k,vs,0) < right_size)) &&
            AdjPrefix(left_size,right_size,us,vs,m,a) &&
            0 <= left && left < left_size &&
            0 <= result && result <= left && result <= right_size &&
            MatchOpt(left,right_size,us,vs,ms,result) &&
            top == 0 && augment_right == -1 &&
            0 <= i && i <= right_size &&
            (forall (k : Z), (0 <= k && k < i) => Znth(k,pp,0) == -1) &&
            IntArray::full(adj,left_size * right_size,a) *
            IntArray::full(match_r,right_size,ms) *
            IntArray::full(seen,right_size,Zeros(right_size)) *
            IntArray::undef_full(stack_left,left_size) *
            IntArray::undef_full(stack_next,left_size) *
            IntArray::seg(parent_right,0,i,pp) *
            IntArray::undef_seg(parent_right,i,right_size) *
            IntArray::full(u,m,us) * IntArray::full(v,m,vs)
        */
        for (int i = 0; i < right_size; i++) parent_right[i] = -1;
        stack_left[top] = left;
        stack_next[top] = 0;
        top++;
        /*@ Inv Assert
            exists a ms ss pp sl sn,
            left_size == left_size@pre && right_size == right_size@pre &&
            m == m@pre && u == u@pre && v == v@pre &&
            0 <= left_size && left_size <= 1000 &&
            0 <= right_size && right_size <= 1000 &&
            0 <= m && m <= 2147483647 && m == Zlength(us) &&
            m == Zlength(vs) && Inputs(left_size,right_size,us,vs) &&
            (forall (k : Z), (0 <= k && k < m) =>
              (0 <= Znth(k,us,0) && Znth(k,us,0) < left_size &&
               0 <= Znth(k,vs,0) && Znth(k,vs,0) < right_size)) &&
            AdjPrefix(left_size,right_size,us,vs,m,a) &&
            0 <= left && left < left_size &&
            0 <= result && result <= left && result <= right_size &&
            MatchOpt(left,right_size,us,vs,ms,result) &&
            0 <= top && top <= left + 1 && top <= left_size &&
            -1 <= augment_right && augment_right < right_size &&
            Search(left,right_size,a,ms,ss,pp,sl,sn,top,augment_right) &&
            IntArray::full(adj,left_size * right_size,a) *
            IntArray::full(match_r,right_size,ms) *
            IntArray::full(seen,right_size,ss) *
            IntArray::full(parent_right,right_size,pp) *
            IntArray::seg(stack_left,0,top,sl) *
            IntArray::undef_seg(stack_left,top,left_size) *
            IntArray::seg(stack_next,0,top,sn) *
            IntArray::undef_seg(stack_next,top,left_size) *
            IntArray::full(u,m,us) * IntArray::full(v,m,vs)
        */
        while (top > 0 && augment_right < 0) {
            int x = stack_left[top - 1];
            int advanced = 0;
            /*@ Inv Assert
                exists a ms ss pp sl sn,
                left_size == left_size@pre && right_size == right_size@pre &&
                m == m@pre && u == u@pre && v == v@pre &&
                0 <= left_size && left_size <= 1000 &&
                0 <= right_size && right_size <= 1000 &&
                0 <= m && m <= 2147483647 && m == Zlength(us) &&
                m == Zlength(vs) && Inputs(left_size,right_size,us,vs) &&
                (forall (k : Z), (0 <= k && k < m) =>
                  (0 <= Znth(k,us,0) && Znth(k,us,0) < left_size &&
                   0 <= Znth(k,vs,0) && Znth(k,vs,0) < right_size)) &&
                AdjPrefix(left_size,right_size,us,vs,m,a) &&
                0 <= left && left < left_size &&
                0 <= result && result <= left && result <= right_size &&
                MatchOpt(left,right_size,us,vs,ms,result) &&
                0 <= top && top <= left + 1 && top <= left_size &&
                -1 <= augment_right && augment_right < right_size &&
                Search(left,right_size,a,ms,ss,pp,sl,sn,top,augment_right) &&
                1 <= top && augment_right == -1 && advanced == 0 &&
                x == Znth(top - 1,sl,0) && 0 <= x && x <= left &&
                0 <= x * right_size &&
                x * right_size + right_size <= left_size * right_size &&
                0 <= r && r <= right_size && r == Znth(top - 1,sn,0) &&
                ((r < right_size && Znth(r,ss,0) == 0 &&
                  0 <= Znth(r,ms,0)) => top < left_size) &&
                IntArray::full(adj,left_size * right_size,a) *
                IntArray::full(match_r,right_size,ms) *
                IntArray::full(seen,right_size,ss) *
                IntArray::full(parent_right,right_size,pp) *
                IntArray::seg(stack_left,0,top,sl) *
                IntArray::undef_seg(stack_left,top,left_size) *
                IntArray::seg(stack_next,0,top,sn) *
                IntArray::undef_seg(stack_next,top,left_size) *
                IntArray::full(u,m,us) * IntArray::full(v,m,vs)
            */
            for (int r = stack_next[top - 1]; r < right_size; r++) {
                stack_next[top - 1] = r + 1;
                if (!adj[x * right_size + r] || seen[r]) continue;
                seen[r] = 1;
                parent_right[r] = x;
                if (match_r[r] < 0) {
                    augment_right = r;
                    break;
                }
                stack_left[top] = match_r[r];
                stack_next[top] = 0;
                top++;
                advanced = 1;
                break;
            }
            if (!advanced && augment_right < 0) top--;
        }
        /*@ Assert
            exists a ms pp,
            left_size == left_size@pre && right_size == right_size@pre &&
            m == m@pre && u == u@pre && v == v@pre &&
            0 <= left_size && left_size <= 1000 &&
            0 <= right_size && right_size <= 1000 &&
            0 <= m && m <= 2147483647 && m == Zlength(us) &&
            m == Zlength(vs) && Inputs(left_size,right_size,us,vs) &&
            (forall (k : Z), (0 <= k && k < m) =>
              (0 <= Znth(k,us,0) && Znth(k,us,0) < left_size &&
               0 <= Znth(k,vs,0) && Znth(k,vs,0) < right_size)) &&
            AdjPrefix(left_size,right_size,us,vs,m,a) &&
            0 <= left && left < left_size &&
            0 <= result && result <= left && result <= right_size &&
            0 <= top && top <= left_size &&
            -1 <= augment_right && augment_right < right_size &&
            SearchOutcome(left,right_size,us,vs,a,ms,pp,augment_right,result) &&
            IntArray::full(adj,left_size * right_size,a) *
            IntArray::full(match_r,right_size,ms) *
            IntArray::undef_full(seen,right_size) *
            IntArray::full(parent_right,right_size,pp) *
            IntArray::undef_full(stack_left,left_size) *
            IntArray::undef_full(stack_next,left_size) *
            IntArray::full(u,m,us) * IntArray::full(v,m,vs)
        */
        if (augment_right >= 0) {
            int r = augment_right;
            /*@ Inv Assert
                exists a ms pp,
                left_size == left_size@pre && right_size == right_size@pre &&
                m == m@pre && u == u@pre && v == v@pre &&
                0 <= left_size && left_size <= 1000 &&
                0 <= right_size && right_size <= 1000 &&
                0 <= m && m <= 2147483647 && m == Zlength(us) &&
                m == Zlength(vs) && Inputs(left_size,right_size,us,vs) &&
                (forall (k : Z), (0 <= k && k < m) =>
                  (0 <= Znth(k,us,0) && Znth(k,us,0) < left_size &&
                   0 <= Znth(k,vs,0) && Znth(k,vs,0) < right_size)) &&
                AdjPrefix(left_size,right_size,us,vs,m,a) &&
                0 <= left && left < left_size &&
                0 <= result && result <= left && result <= right_size &&
                0 <= top && top <= left_size &&
                0 <= augment_right && augment_right < right_size &&
                -1 <= r && r < right_size &&
                FlipState(left,right_size,us,vs,a,ms,pp,augment_right,r,result) &&
                IntArray::full(adj,left_size * right_size,a) *
                IntArray::full(match_r,right_size,ms) *
                IntArray::undef_full(seen,right_size) *
                IntArray::full(parent_right,right_size,pp) *
                IntArray::undef_full(stack_left,left_size) *
                IntArray::undef_full(stack_next,left_size) *
                IntArray::full(u,m,us) * IntArray::full(v,m,vs)
            */
            while (r >= 0) {
                int x = parent_right[r];
                int next_r = -1;
                /*@ Inv Assert
                    exists a ms pp,
                    left_size == left_size@pre && right_size == right_size@pre &&
                    m == m@pre && u == u@pre && v == v@pre &&
                    0 <= left_size && left_size <= 1000 &&
                    0 <= right_size && right_size <= 1000 &&
                    0 <= m && m <= 2147483647 && m == Zlength(us) &&
                    m == Zlength(vs) && Inputs(left_size,right_size,us,vs) &&
                    (forall (k : Z), (0 <= k && k < m) =>
                      (0 <= Znth(k,us,0) && Znth(k,us,0) < left_size &&
                       0 <= Znth(k,vs,0) && Znth(k,vs,0) < right_size)) &&
                    AdjPrefix(left_size,right_size,us,vs,m,a) &&
                    0 <= left && left < left_size &&
                    0 <= result && result <= left && result <= right_size &&
                    0 <= top && top <= left_size &&
                    0 <= augment_right && augment_right < right_size &&
                    0 <= r && r < right_size && x == Znth(r,pp,0) &&
                    FlipState(left,right_size,us,vs,a,ms,pp,augment_right,r,result) &&
                    0 <= old_r && old_r <= right_size &&
                    -1 <= next_r && next_r < right_size &&
                    PartnerScan(ms,x,old_r,next_r) &&
                    IntArray::full(adj,left_size * right_size,a) *
                    IntArray::full(match_r,right_size,ms) *
                    IntArray::undef_full(seen,right_size) *
                    IntArray::full(parent_right,right_size,pp) *
                    IntArray::undef_full(stack_left,left_size) *
                    IntArray::undef_full(stack_next,left_size) *
                    IntArray::full(u,m,us) * IntArray::full(v,m,vs)
                */
                for (int old_r = 0; old_r < right_size; old_r++) {
                    if (match_r[old_r] == x) next_r = old_r;
                }
                match_r[r] = x;
                r = next_r;
            }
            result++;
        }
        /*@ Assert
            exists a ms,
            left_size == left_size@pre && right_size == right_size@pre &&
            m == m@pre && u == u@pre && v == v@pre &&
            0 <= left_size && left_size <= 1000 &&
            0 <= right_size && right_size <= 1000 &&
            0 <= m && m <= 2147483647 && m == Zlength(us) &&
            m == Zlength(vs) && Inputs(left_size,right_size,us,vs) &&
            (forall (k : Z), (0 <= k && k < m) =>
              (0 <= Znth(k,us,0) && Znth(k,us,0) < left_size &&
               0 <= Znth(k,vs,0) && Znth(k,vs,0) < right_size)) &&
            AdjPrefix(left_size,right_size,us,vs,m,a) &&
            0 <= left && left < left_size &&
            0 <= result && result <= left + 1 && result <= right_size &&
            0 <= top && top <= left_size &&
            -1 <= augment_right && augment_right < right_size &&
            MatchOpt(left + 1,right_size,us,vs,ms,result) &&
            IntArray::full(adj,left_size * right_size,a) *
            IntArray::full(match_r,right_size,ms) *
            IntArray::undef_full(seen,right_size) *
            IntArray::undef_full(parent_right,right_size) *
            IntArray::undef_full(stack_left,left_size) *
            IntArray::undef_full(stack_next,left_size) *
            IntArray::full(u,m,us) * IntArray::full(v,m,vs)
        */
        free(seen) /*@ where count = right_size */;
        free(stack_left) /*@ where count = left_size */;
        free(stack_next) /*@ where count = left_size */;
        free(parent_right) /*@ where count = right_size */;
    }
    /*@ Assert
        left_size == left_size@pre && right_size == right_size@pre &&
        m == m@pre && u == u@pre && v == v@pre &&
        0 <= left_size && left_size <= 1000 &&
        0 <= right_size && right_size <= 1000 &&
        0 <= m && m <= 2147483647 && m == Zlength(us) &&
        m == Zlength(vs) && Inputs(left_size,right_size,us,vs) &&
        (forall (k : Z), (0 <= k && k < m) =>
          (0 <= Znth(k,us,0) && Znth(k,us,0) < left_size &&
           0 <= Znth(k,vs,0) && Znth(k,vs,0) < right_size)) &&
        0 <= result && result <= left_size && result <= right_size &&
        Answer(left_size,right_size,us,vs,result) &&
        IntArray::undef_full(adj,left_size * right_size) *
        IntArray::undef_full(match_r,right_size) *
        IntArray::full(u,m,us) * IntArray::full(v,m,vs)
    */
    free(adj) /*@ where count = left_size * right_size */;
    free(match_r) /*@ where count = right_size */;
    return result;
}
