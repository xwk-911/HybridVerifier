#include "sll_def.h"

/*@ Extern Coq
      (Permutation : list Z -> list Z -> Prop)
      (increasing : list Z -> Prop)
 */
/*@ Import Coq Require Import PVbench.Algorithms.sll_insertion_sort.rocq.spec_lib */

                                                                                      

                                                      
                                           
                                              
                                                       
   

struct list * insertion(struct list * p, struct list * node)
              
                                              
                          
                                                         
                       
                                                     
     
{
  struct list * res = p;
  struct list * * p2 = & res;
                
                 
                                       
                          
                         
                        
                                 
                                            
                                                
    
  while (* p2 != (void * )0 && (* p2) -> data < node -> data) {
    p2 = &((* p2) -> next);
  }
            
                 
                                         
                            
                            
                          
                                   
                               
                                            
                                                   
        
                              
                                         
                            
                         
                 
                                    
                          
                                   
                               
                                    
                              
                                                
                        
                                                   
    
  node -> next = * p2;
  * p2 = node;
            
                      
                                         
                            
                            
                                   
                                       
                                         
                                
                                 
                                                      
        
                                   
                                         
                            
                         
                 
                                    
                                   
                                       
                                         
                                
                                   
                                               
                              
                                                
                       
    
  return res;
}

struct list * insertion_sort(struct list * x)
  /*@ With l
      Require sll(x, l)
      Ensure exists l0,
               Permutation(l, l0) && increasing(l0) &&
               sll(__return, l0)
   */
{
  struct list * res = (void *)0, * p = x, * q;
                
                    
                                        
                                              
                              
                               
    
  while (p != (void * )0) {
    q = p -> next;
    res = insertion(res, p);
    p = q;
  }
  return res;
}
