struct list {
  int data;
  struct list *next;
  struct list *prev;
};

struct queue {
  struct list * head;
  struct list * tail;
};

/*@ Import Coq Require Import PVbench.Data_structures.dll_queue.rocq.spec_lib */

/*@ Extern Coq (store_queue : Z -> list Z -> Assertion)
               (dllseg: Z -> Z -> Z -> Z -> list Z -> Assertion)
 */
