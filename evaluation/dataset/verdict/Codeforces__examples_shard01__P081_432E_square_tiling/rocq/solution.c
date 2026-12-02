  
                                                          
  
                                                                            
                                                                            
                                                                               
                                                                         
                                                                             
                                                                               
                        
   

                     
                      

/*@ Import Coq Require Import PVbench.Codeforces.examples_shard01.P081_432E_square_tiling.rocq.spec_lib */
/*@ Extern Coq
      (Pre : Z -> Z -> Prop)
      (SquareTiling : Z -> Z -> list(list Z) -> Prop)
      (Flatten : list(list Z) -> list Z)
      (Spec : Z -> Z -> list(list Z) -> Prop)
      (concat : {A} -> list(list A) -> list A)
      (Znth : {A} -> Z -> list A -> A -> A)
      (Zlength : {A} -> list A -> Z)
      (Forall : {A} -> (A -> Prop) -> list A -> Prop)
      (Permutation : {A} -> list A -> list A -> Prop)
*/

                                                                                                          
                                                                                                            
              
                                             
                                              
  

              
                                                                       
                                                                      
                                                               
  

              
                                      
  

              
                                        
                                                                      
                                                                   
                                                                                         
                                                                                       
                                                          
                                                                       
                                                                      
                                                                                     
  

              
                                                              
                                                                        
  

              
                                                                         
                                                            
  

#define MAXN 105

                                                                       
                                                                             
static int conflicts(const char *g, int n, int m,
                     int i, int j, char c, char left_override)
                        
           
                                                 
                                           
                                                                        
                                                      
                                     
          
                        
                                                                
                        
                                                                     
                            
                                     
  
{
                 
                                                               
                     
                                                               
                     
                                                           
                 
                                                           
    if (i > 0 && g[(i - 1) * m + j] == c) return 1;
    if (i + 1 < n && g[(i + 1) * m + j] == c) return 1;
    if (j + 1 < m && g[i * m + j + 1] == c) return 1;
    if (j > 0) {
        char left = left_override ? left_override : g[i * m + j - 1];
        if (left == c) return 1;
    } else if (left_override == c) {
        return 1;
    }
    return 0;
}

                                                                  
static char cell_colour(const char *g, int n, int m,
                        int i, int j, char left_override)
                        
           
                                                 
                                           
                                                  
                                                      
                                     
          
                                                                   
                            
                                     
  
{
                  
                                                   
                                                                           
                                       
                                       
                                        
                                        
                                                              
                               
                                           
                                
                                                           
                                                  
                                                     
      
    for (char c = 'A'; c <= 'Z'; c++)
        if (!conflicts(g, n, m, i, j, c, left_override)
                                      )
            return c;
    return 'Z';
}

                                                                  
static int can_place(const char *g, int n, int m,
                     int i, int j, int s, char c)
                        
           
                                                 
                                           
                                                 
                                                      
                                     
          
                                                             
                                                                  
                            
                                     
  
{
    if (i + s > n || j + s > m)
        return 0;
                  
                                                   
                                                                 
                                       
                                       
                                        
                                        
                                       
                                       
                                                             
                                             
                                           
                                
                                                             
                                                   
                                                     
      
    for (int r = i; r < i + s; r++)
                      
                                                       
                                                                     
                                           
                                           
                                            
                                            
                                           
                                           
                                                                 
                                                
                                                 
                                   
                                                                         
                                               
                                    
                                                                 
                                                                     
                                                         
          
        for (int q = j; q < j + s; q++)
            if (g[r * m + q])
                return 0;
                  
                                                   
                                                                 
                                       
                                       
                                        
                                        
                                       
                                       
                                                             
                                             
                                            
                                            
                                                         
                                                        
                                                
                                                             
                                           
                                
                                                             
                                             
                                                           
                                                     
                                                     
      
    for (int q = j; q < j + s; q++) {                                    
        if (i > 0 && g[(i - 1) * m + q] == c) return 0;
        if (i + s < n && g[(i + s) * m + q] == c) return 0;
    }
                  
                                                   
                                                                 
                                       
                                       
                                        
                                        
                                       
                                       
                                                             
                                             
                                            
                                          
                                                       
                                                        
                                              
                                                           
                                           
                                
                                                             
                                             
                                                           
                                                 
                                                         
                                                     
                                                     
      
    for (int r = i; r < i + s; r++) {                                      
        if (j > 0 && g[r * m + j - 1] == c) return 0;
        if (j + s < m && g[r * m + j + s] == c) return 0;
    }
    return 1;
}

                                           
static void solver(int n, int m, char *g)
/*@ Require
      1 <= n && n <= 100 && 1 <= m && m <= 100 && CharArray::full_shape(g, n * m)
    Ensure
      exists (out : list(list Z)), Spec(n, m, out) &&
        CharArray::full(g, n * m, concat(out))
*/
{
                  
                                                   
                                       
                                       
                                 
                      
                                             
                                          
                                                       
      
    for (int i = 0; i < n; i++)
                      
                                                       
                                           
                                           
                                                            
                           
                                                                         
                          
                                                 
                                                  
                                                           
          
        for (int j = 0; j < m; j++)
            g[i * m + j] = 0;
                  
                                                   
                                       
                                       
                                 
                      
                                             
                                  
                                                                  
                                                       
      
    for (int i = 0; i < n; i++)
                      
                                                       
                                           
                                           
                                                            
                           
                                                                         
                          
                                                 
                                      
                                                  
                                                            
                                                           
          
        for (int j = 0; j < m; j++) {
            if (g[i * m + j])
                          
                                                               
                                                   
                                                   
                                                                   
                                  
                                                         
                                              
                                                          
                                                                        
                                                                   
                  
                continue;
            char c = 0;
                          
                                                           
                                               
                                               
                                                               
                                                 
                              
                                                     
                                          
                                                        
                                                      
                                                                
                                                                         
                                      
                                                            
                                                                           
                                                               
              
            for (char t = 'A'; t <= 'Z'; t++)
                if (can_place(g, n, m, i, j, 1, t)) {
                    c = t;
                              
                                                                   
                                                       
                                                       
                                                                       
                                               
                                      
                                                             
                                                  
                                                                
                                                              
                                                                        
                                                                     
                                                             
                                                                       
                                                               
                                                          
                                                                       
                      
                                                   
                    break;
                }
                                       
            int size = 1;
                          
                                                           
                                               
                                               
                                                               
                                       
                                                                        
                              
                                                     
                                          
                                                        
                                                      
                                                                
                                                                      
                                                                         
                                                         
                                                       
                                                               
              
            while (j + size < m && can_place(g, n, m, i, j, size + 1, c)) {
                                                                                 
                if (cell_colour(g, n, m, i, j + size, c) > c)
                    size++;
                else
                    break;
            }
                      
                                                           
                                               
                                               
                                                               
                                       
                                                                        
                              
                                                     
                                          
                                                        
                                                      
                                                                
                                                          
                                                        
                                                               
              
                          
                                                           
                                               
                                               
                                                               
                                       
                                                                        
                                            
                                        
                                                       
                                                        
                                                                      
                                                          
                                                      
                                                                  
                                                            
                                                        
                                                                               
                                                           
                                                                  
              
            for (int r = i; r < i + size; r++)
                              
                                                               
                                                   
                                                   
                                                                   
                                           
                                                                            
                                                                          
                                      
                                                                                 
                                            
                                                           
                                                            
                                                                          
                                                              
                                                          
                                                                      
                                                                
                                                            
                                                                                   
                                                      
                                                                      
                  
                for (int q = j; q < j + size; q++)
                    g[r * m + q] = c;
        }
}

                 
    
                
                                       
                    
                                                      
                       
                                    
                                      
                                     
                         
        
                
    
