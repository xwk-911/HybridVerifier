struct queue {
  struct list * head;
  struct list * tail;
};

/*@ Import Coq Require Import PVbench.Data_structures.sll_queue.rocq.spec_lib */

/*@ Extern Coq (store_queue : Z -> list Z -> Assertion)
 */
