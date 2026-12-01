#include "sll_def.h"
struct queue {
  struct list * l1;
  struct list * l2;
};

/*@ Import Coq Require Import PVbench.Data_structures.functional_queue.rocq.spec_lib */
/*@ Extern Coq (store_queue : Z -> list Z -> Assertion) */

                                                                                       
                                                          
                                                             

struct list * malloc_list_cell()
                 
                             
                                     
                                         
     
  ;

void free_list_cell(struct list * p)
                                                                 
                
     
  ;

struct list *reverse(struct list *p) 
                    
                     
                                
  
{
   struct list * w = (void *) 0, * v = p;
                
                       
                         
                                     
                                   
        
   while (v) {
                                                     
                     
                                
                 
                                        
                        
                                        
                                        
                              
        
      struct list * t = v -> next;
      v -> next = w;
      w = v;
      v = t;
   }
   return w;
}

void push(struct list * * p, int x)
          
                       
                               
   
{
  struct list * px = malloc_list_cell();
  px -> data = x;
  px -> next = * p;
  * p = px;
}

int pop(struct list * * p)
            
                                
                                       
   
{
  struct list * px = * p;
  int x0 = px -> data;
  * p = px -> next;
  free_list_cell(px);
  return x0;
}

void enqueue(struct queue * q, int x)
/*@ With l
    Require store_queue(q, l)
    Ensure store_queue(q, app(l, cons(x, nil)))
 */
{
                                  
                                   
                                
                                
                                
                      
                    
    
  push(&(q -> l2), x);
}

int dequeue(struct queue * q)
/*@ With x l
    Require store_queue(q, cons(x, l))
    Ensure __return == x && store_queue(q, l)
 */
{
                                  
                 
                                     
                            
                            
                  
                
    
  if (q -> l1 == (void *) 0) {
    q -> l1 = reverse(q -> l2);
    q -> l2 = (void *) 0;
                                 
                   
                             
                              
                            
                      
      
  }
  else {
                                         
                   
                 
                                                     
                              
                              
                                  
                  
      
  }
                                       
                 
                                                   
                            
                            
                                
                
    
  return pop(&(q -> l1));
}
