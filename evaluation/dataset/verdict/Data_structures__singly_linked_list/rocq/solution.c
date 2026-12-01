/*@ Import Coq Require Import PVbench.Data_structures.singly_linked_list.rocq.spec_lib */

#include "sll_def.h"

int length(struct list *p)
/*@ With (l: list Z)
    Require sll(p, l) && Zlength(l) <= 2147483647
    Ensure __return == Zlength(l) && sll(p@pre, l)
*/
{
   int n = 0;
                
                       
                                
                                        
                               
                                             
        
   while (p) {
                                                 
                               
                               
                     
                                    
                                       
                                        
                                        
                                                 
        
      n++;
      p = p -> next;
   }
   return n;
}

struct list *reverse(struct list *p) 
/*@ With (l: list Z)
    Require sll(p, l)
    Ensure sll(__return, rev(l))
*/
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

struct list *append(struct list *x, struct list *y)
/*@ With l1 l2
    Require sll(x, l1) * sll(y, l2)
    Ensure sll(__return, app(l1, l2))
*/
{
  struct list *t, *u;
  if (x == (void *)0) {
    return y;
  } else {
                                   
                                               
                               
                                                           
                                  
                                   
                                   
      
    t = x;
    u = t -> next;
                  
                         
                                                   
                                                 
                                       
                               
                                    
      
    while (u != (void *)0) {
                                                    
                                               
                                   
                                                       
                                      
                           
                                    
                                    
                                        
        
      t = u;
      u = t -> next;
    }
    t -> next = y;
    return x;
  }
}
