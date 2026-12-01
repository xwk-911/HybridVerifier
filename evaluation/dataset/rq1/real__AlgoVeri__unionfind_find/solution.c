#include <stdbool.h>

/*@ Extern Coq
  (Valid : list Z -> list Z -> Prop)
  (Representative : list Z -> list Z -> Z -> Z)
  (Stable : list Z -> list Z -> list Z -> Prop)
  (RootRepresentative : list Z -> list Z -> Z -> Z -> Prop)
*/
/*@ Import Coq Require Import PVbenchAlgoVeri.AlgoVeri.unionfind_find.rocq.spec_lib */

int algoveri_unionfind_find(int i, int *parent, int n)
/*@ With (pp : list Z) (rr : list Z)
 Require 1 <= n && n <= 2147483647 && n == Zlength(pp) && n == Zlength(rr) &&
  0 <= i && i < n && Valid(pp,rr) && IntArray::full(parent,n,pp)
 Ensure exists (result_parent : list Z), Zlength(result_parent) == n && Valid(result_parent,rr) &&
  __return == Representative(pp,rr,i) && Stable(pp,result_parent,rr) &&
  IntArray::full(parent,n,result_parent) */
{
    if (i < 0 || i >= n) return i;
    int root = i;
    /*@ Inv Assert
      1 <= n && n <= 2147483647 &&
      n == Zlength(pp) && n == Zlength(rr) && Valid(pp,rr) &&
      i == i@pre && 0 <= i && i < n &&
      0 <= root && root < n &&
      Representative(pp,rr,root) == Representative(pp,rr,i@pre) &&
      IntArray::full(parent,n,pp)
    */
    while (0 <= root && root < n && parent[root] != root) root = parent[root];
    /*@ Inv Assert exists (current : list Z),
      1 <= n && n <= 2147483647 &&
      n == Zlength(pp) && n == Zlength(rr) && n == Zlength(current) &&
      Valid(pp,rr) && Valid(current,rr) && Stable(pp,current,rr) &&
      0 <= i@pre && i@pre < n &&
      0 <= i && i < n && 0 <= root && root < n &&
      root == Representative(pp,rr,i@pre) &&
      RootRepresentative(current,rr,i,root) &&
      IntArray::full(parent,n,current)
    */
    while (0 <= i && i < n && parent[i] != i) {
        int next = parent[i];
        parent[i] = root;
        i = next;
    }
    return root;
}
