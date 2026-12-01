/*@ Import Coq Require Import PVbench.Algorithms.kosaraju.rocq.spec_lib */
/*@ Extern Coq (AdjGraph :: *) */
/*@ Extern Coq
               (mutually_reachable: AdjGraph -> Z -> Z -> Prop)
               (AdjGraphValid: AdjGraph -> Prop)
               (csr_wf2_core: AdjGraph -> list Z -> list Z -> Prop)
               (csr2_faithful: AdjGraph -> list Z -> list Z -> Prop)
               (adj_verts: AdjGraph -> Z)
               (m_of: list Z -> Z)
               (csr_lo: Z -> list Z -> Z)
               (Znth: {A} -> Z -> list A -> A -> A)
                */

                                                                          
                                 
              
                                                               
                                                
                                                                   
                                                                    
                                         
                                  
                                         
                                                   
                  
void dfs1(int const u, int const n,
          int const *const radj_col, int const *const radj_row,
          int *const vis1, int *const fin, int *const timer_p);
void dfs2(int const root, int const u, int const n,
          int const *const fadj_col, int const *const fadj_row,
          int *const vis2, int *const sid);

                                           
int *malloc_int_array(int n);

void free_int_array(int *a);

                                                                        

                                                                          
                                                                         
                                                                         
                                                                         
                                                                         
                                                                         
                                                                          
                                                                         
                                                                         
                                                                         
                                                                          
                                                                          
                                                                         
                                                                          
                                                                          
                                                                          
                                                                         
                                                                         
                                                                          
                                                                          

void transpose(int n, int m,
               int *fadj_col, int *fadj_row,
               int *radj_col, int *radj_row, int *pos)

{
                                                               

  for (int v = 0; v < n; v++) {

    radj_row[v] = 0;
  }
                                                                        
                             

  for (int j = 0; j < m; j++) {

    int v = fadj_col[j];

    radj_row[v] = radj_row[v] + 1;
  }
                                                               
                                                                   
  int sum = 0;

  for (int v = 0; v < n; v++) {

    int deg = radj_row[v];
    radj_row[v] = sum;
    pos[v] = sum;
    sum = sum + deg;
  }
  radj_row[n] = sum;
                                                                       
                                                                        
                                                                        
                                 

  for (int u = 0; u < n; u++) {

    int lo = fadj_row[u];
    int hi = fadj_row[u + 1];
    int j = lo;

    while (j < hi) {
      int v = fadj_col[j];

      int p = pos[v];

      radj_col[p] = u;
      pos[v] = p + 1;
      j = j + 1;
    }
  }

}

                                                                          
                                                                         
                                                                         
                                                                         
                                                                         
                                                                         
                                                                         
                                                                         
                                                                         
                                                                          
void kosaraju(int n, int *fadj_col, int *fadj_row, int *sid)
/*@ With g fadj_col_l fadj_row_l sid_l
    Require
      1 <= n && n <= 2147483646 &&
      csr2_faithful(g, fadj_col_l, fadj_row_l) &&
      AdjGraphValid(g) &&
      csr_wf2_core(g, fadj_col_l, fadj_row_l) &&
      csr_lo(0, fadj_row_l) == 0 &&
      adj_verts(g) == n &&
      m_of(fadj_row_l) > 0 &&
      IntArray::full(fadj_col, m_of(fadj_row_l), fadj_col_l) *
      IntArray::full(fadj_row, n + 1, fadj_row_l) *
      IntArray::full(sid, n, sid_l)
    Ensure
      exists sid_l_,
      (forall (u: Z), (0 <= u && u < n) =>
         (forall (v: Z), (0 <= v && v < n) =>
            ((Znth(u, sid_l_, 0) == Znth(v, sid_l_, 0) => mutually_reachable(g, u, v))
             && (mutually_reachable(g, u, v) => Znth(u, sid_l_, 0) == Znth(v, sid_l_, 0))))) &&
      IntArray::full(fadj_col, m_of(fadj_row_l), fadj_col_l) *
      IntArray::full(fadj_row, n + 1, fadj_row_l) *
      IntArray::full(sid, n, sid_l_)
*/
{
  int m = fadj_row[n];
  int *radj_col = malloc_int_array(m);
  int *radj_row = malloc_int_array(n + 1);
  int *pos = malloc_int_array(n);
  int *vis1 = malloc_int_array(n);
  int *fin = malloc_int_array(n);
  int *vis2 = malloc_int_array(n);
  int timer = 0;

                                                                      
                                             

                                        

  for (int u = 0; u < n; u++) {

    vis1[u] = 0;
    vis2[u] = 0;
  }
                                                                

                                                                     
                                                                   
                                             

                                                                  
                                                                      
                                                               

  for (int u = 0; u < n; u++) {

    if (vis1[u] == 0) {

      dfs1(u, n, radj_col, radj_row, vis1, fin, &timer)
          ;

    }
  }

                                                                  
                                                        

  for (int i = 0; i < n; i++) {
    pos[i] = fin[n - 1 - i];
  }

                                                                        
                                                         

  for (int k = 0; k < n; k++) {

    int root = pos[k];

    if (vis2[root] == 0) {
                                                                            
                                                                         
                                                           
                                                                     
                                                                          
                                                                          
                                                                      
      sid[root] = root;
                                                                            
                                                                         
                                  

      dfs2(root, root, n, fadj_col, fadj_row, vis2, sid)
          ;
                                                                             

    }
  }

                                                                         
                                                                           

                                                                  
                                                                      
  free_int_array(radj_col) ;
  free_int_array(radj_row) ;
  free_int_array(pos)      ;
  free_int_array(vis1)     ;
  free_int_array(fin)      ;
  free_int_array(vis2)     ;
}
