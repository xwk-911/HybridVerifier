struct queue {
  struct list * l1;
  struct list * l2;
};

/*@ Import Coq Require Import PVbench.Data_structures.functional_queue.rocq.spec_lib */

/*@ Extern Coq (store_queue : Z -> list Z -> Assertion)
 */
