#include <stdbool.h>
#include <stdlib.h>

/*@ Extern Coq (Inputs : Z -> Z -> list Z -> list Z -> Prop) (Answer : Z -> Z -> list Z -> list Z -> Z -> Prop) */
/*@ Import Coq Require Import PVbenchAlgoVeri.AlgoVeri.max_matching.rocq.operational */
int algoveri_max_matching(int left_size, int right_size, int m, int *u, int *v)
/*@ With (us : list Z) (vs : list Z)
 Require 0 <= left_size && left_size <= 1000 && 0 <= right_size && right_size <= 1000 &&
 0 <= m && m <= 2147483647 && m == Zlength(us) && Inputs(left_size,right_size,us,vs) &&
 IntArray::full(u,m,us) * IntArray::full(v,m,vs)
 Ensure Answer(left_size,right_size,us,vs,__return) &&
 IntArray::full(u,m,us) * IntArray::full(v,m,vs) */
{
    int *adj = calloc((size_t)left_size * (size_t)right_size, sizeof(int));
    int *match_r = malloc((size_t)right_size * sizeof(int));
    for (int i = 0; i < m; i++) {
        adj[u[i] * right_size + v[i]] = 1;
    }
    for (int r = 0; r < right_size; r++) match_r[r] = -1;
    int result = 0;
    for (int left = 0; left < left_size; left++) {
        int *seen = calloc((size_t)right_size, sizeof(int));
        int *stack_left = malloc((size_t)left_size * sizeof(int));
        int *stack_next = malloc((size_t)left_size * sizeof(int));
        int *parent_right = malloc((size_t)right_size * sizeof(int));
        int top = 0, augment_right = -1;
        for (int i = 0; i < right_size; i++) parent_right[i] = -1;
        stack_left[top] = left;
        stack_next[top] = 0;
        top++;
        while (top > 0 && augment_right < 0) {
            int x = stack_left[top - 1];
            int advanced = 0;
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
        if (augment_right >= 0) {
            int r = augment_right;
            while (r >= 0) {
                int x = parent_right[r];
                int next_r = -1;
                for (int old_r = 0; old_r < right_size; old_r++) {
                    if (match_r[old_r] == x) next_r = old_r;
                }
                match_r[r] = x;
                r = next_r;
            }
            result++;
        }
        free(seen);
        free(stack_left);
        free(stack_next);
        free(parent_right);
    }
    free(adj);
    free(match_r);
    return result;
}
