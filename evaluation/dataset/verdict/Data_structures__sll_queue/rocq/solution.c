#include "sll_def.h"
struct queue {
  struct list * head;
  struct list * tail;
};

/*@ Import Coq Require Import PVbench.Data_structures.sll_queue.rocq.spec_lib */
/*@ Extern Coq (store_queue : Z -> list Z -> Assertion) */

                                                                                
                                                          
                                                      

struct list * malloc_list_cell()
                 
                             
                                     
                                  
     
  ;

void free_list_cell(struct list * p)
                                                                 
                
     
  ;

struct queue * malloc_queue_cell()
                 
                             
                                     
                                  
     
  ;

void free_queue_cell(struct queue * p)
                                                                 
                
     
  ;

void enqueue(struct queue * q, int x)
/*@ With l
    Require store_queue(q, l)
    Ensure store_queue(q, app(l, cons(x, nil)))
 */
{
                                    
                                   
                     
                                    
                                    
                                    
                                    
                               
    
  struct list * p;
  p = malloc_list_cell();
  q -> tail -> data = x;
  q -> tail -> next = p;
  q -> tail = p;
}

int dequeue(struct queue * q)
/*@ With x l
    Require store_queue(q, cons(x, l))
    Ensure __return == x && store_queue(q, l)
 */
{
                                              
                     
                                   
                                    
                                    
                                    
                                            
                                    
                                    
                                   
    
  int x0;
  struct list * p;
  p = q -> head;
  x0 = p -> data;
  q -> head = p -> next;
  free_list_cell(p);
  return x0;
}

struct queue * init_empty_queue()
/*@ Require emp
    Ensure store_queue(__return, nil)
 */
{
  struct queue * q;
  q = malloc_queue_cell();
  q -> head = malloc_list_cell();
  q -> tail = q -> head;
  return q;
}
