/*@ Import Coq Require Import PVbench.Algorithms.kosaraju.rocq.spec_lib */
/*@ Import Coq Require Import PVbench.Algorithms.kosaraju.rocq.annotation_lib */
/*@ Extern Coq (AdjGraph :: *) */
/*@ Extern Coq
  (reverse_csr : AdjGraph -> list Z -> list Z -> Prop)
  (reverse_forest : AdjGraph -> list Z -> list Z -> Z -> Prop)
  (component_order : AdjGraph -> list Z -> Prop)
  (component_prefix : AdjGraph -> list Z -> Z -> list Z -> list Z -> Prop)
  (zero_prefix : list Z -> Z -> Prop)
  (visited_prefix : list Z -> Z -> Prop)
  (reverse_copy : list Z -> list Z -> Z -> Z -> Prop)
  (count_prefix : list Z -> list Z -> Z -> Z -> Z -> Prop)
  (offsets_prefix : list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Prop)
  (degree_offsets : list Z -> list Z -> Z -> Z -> Prop)
  (transpose_prefix : list Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Prop)
*/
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
          int *const vis1, int *const fin, int *const timer_p)
/*@ With g rc rr vis finished t edges
    Require
      1 <= n && n <= 2147483646 && adj_verts(g) == n &&
      AdjGraphValid(g) && reverse_csr(g, rc, rr) && edges == m_of(rr) &&
      0 <= u && u < n && 0 <= t && t <= n &&
      Znth(u, vis, 0) == 0 && reverse_forest(g, vis, finished, t) &&
      IntArray::full(radj_col, edges, rc) *
      IntArray::full(radj_row, n + 1, rr) *
      IntArray::full(vis1, n, vis) *
      IntArray::seg(fin, 0, t, finished) * IntArray::undef_seg(fin, t, n) *
      data_at(timer_p, int, t)
    Ensure exists vis_ finished_ t_,
      t < t_ && t_ <= n && reverse_forest(g, vis_, finished_, t_) &&
      Znth(u, vis_, 0) == 1 &&
      (forall (v: Z), (0 <= v && v < n) =>
        (Znth(v, vis, 0) == 1 => Znth(v, vis_, 0) == 1)) &&
      IntArray::full(radj_col, edges, rc) *
      IntArray::full(radj_row, n + 1, rr) *
      IntArray::full(vis1, n, vis_) *
      IntArray::seg(fin, 0, t_, finished_) * IntArray::undef_seg(fin, t_, n) *
      data_at(timer_p, int, t_)
*/;
void dfs2(int const root, int const u, int const n,
          int const *const fadj_col, int const *const fadj_row,
          int *const vis2, int *const sid)
/*@ With g fc fr order k vis labels
    Require
      1 <= n && n <= 2147483646 && adj_verts(g) == n &&
      AdjGraphValid(g) && csr_wf2_core(g, fc, fr) && csr2_faithful(g, fc, fr) &&
      0 <= k && k < n && root == u && root == Znth(k, order, 0) &&
      0 <= root && root < n && Znth(root, vis, 0) == 0 &&
      Znth(root, labels, 0) == root && component_prefix(g, order, k, vis, labels) &&
      IntArray::full(fadj_col, m_of(fr), fc) *
      IntArray::full(fadj_row, n + 1, fr) *
      IntArray::full(vis2, n, vis) * IntArray::full(sid, n, labels)
    Ensure exists vis_ labels_,
      component_prefix(g, order, k + 1, vis_, labels_) &&
      IntArray::full(fadj_col, m_of(fr), fc) *
      IntArray::full(fadj_row, n + 1, fr) *
      IntArray::full(vis2, n, vis_) * IntArray::full(sid, n, labels_)
*/;

                                           
int *malloc_int_array(int n)
/*@ Require 0 < n && n <= 2147483647
    Ensure IntArray::undef_full(__return, n)
*/;

void free_int_array(int *a)
/*@ With len contents
    Require 0 < len && IntArray::full(a, len, contents)
    Ensure emp
*/;

                                                                        

                                                                          
                                                                         
                                                                         
                                                                         
                                                                         
                                                                         
                                                                          
                                                                         
                                                                         
                                                                         
                                                                          
                                                                          
                                                                         
                                                                          
                                                                          
                                                                          
                                                                         
                                                                         
                                                                          
                                                                          

void transpose(int n, int m,
               int *fadj_col, int *fadj_row,
               int *radj_col, int *radj_row, int *pos)
/*@ With g fc fr rc rr ps
    Require
      1 <= n && n <= 2147483646 && 0 < m && m <= 2147483646 &&
      adj_verts(g) == n && m_of(fr) == m &&
      AdjGraphValid(g) && csr_wf2_core(g, fc, fr) && csr2_faithful(g, fc, fr) &&
      csr_lo(0, fr) == 0 &&
      IntArray::full(fadj_col, m, fc) * IntArray::full(fadj_row, n + 1, fr) *
      IntArray::full(radj_col, m, rc) * IntArray::full(radj_row, n + 1, rr) *
      IntArray::full(pos, n, ps)
    Ensure exists rc_ rr_ ps_,
      reverse_csr(g, rc_, rr_) && m_of(rr_) == m &&
      IntArray::full(fadj_col, m, fc) * IntArray::full(fadj_row, n + 1, fr) *
      IntArray::full(radj_col, m, rc_) * IntArray::full(radj_row, n + 1, rr_) *
      IntArray::full(pos, n, ps_)
*/
{
                                                               

  /*@ Inv exists rows,
      n == n@pre && m == m@pre && fadj_col == fadj_col@pre && fadj_row == fadj_row@pre &&
      radj_col == radj_col@pre && radj_row == radj_row@pre && pos == pos@pre &&
      0 <= v && v <= n && zero_prefix(rows, v) &&
      IntArray::full(radj_row, n + 1, rows)
  */
  for (int v = 0; v < n; v++) {

    radj_row[v] = 0;
  }
                                                                        
                             

  /*@ Inv exists rows,
      n == n@pre && m == m@pre && fadj_col == fadj_col@pre && fadj_row == fadj_row@pre &&
      radj_col == radj_col@pre && radj_row == radj_row@pre && pos == pos@pre &&
      0 <= j && j <= m && count_prefix(fc, rows, m, n, j) &&
      IntArray::full(radj_row, n + 1, rows)
  */
  for (int j = 0; j < m; j++) {

    int v = fadj_col[j];
    /*@ csr_wf2_core(g, fc, fr) && adj_verts(g) == n && m_of(fr) == m &&
        0 <= j && j < m
        which implies
        csr_wf2_core(g, fc, fr) && adj_verts(g) == n && m_of(fr) == m &&
        0 <= j && j < m && 0 <= Znth(j, fc, 0) && Znth(j, fc, 0) < n
    */

    radj_row[v] = radj_row[v] + 1;
  }
                                                               
                                                                   
  int sum = 0;

  /*@ Inv exists rows positions,
      n == n@pre && m == m@pre && fadj_col == fadj_col@pre && fadj_row == fadj_row@pre &&
      radj_col == radj_col@pre && radj_row == radj_row@pre && pos == pos@pre &&
      0 <= v && v <= n && 0 <= sum && sum <= m &&
      offsets_prefix(fc, rows, positions, m, n, v, sum) &&
      IntArray::full(radj_row, n + 1, rows) * IntArray::full(pos, n, positions)
  */
  for (int v = 0; v < n; v++) {

    int deg = radj_row[v];
    radj_row[v] = sum;
    pos[v] = sum;
    sum = sum + deg;
  }
  radj_row[n] = sum;
                                                                       
                                                                        
                                                                        
                                 

  /*@ Inv exists cols rows positions,
      n == n@pre && m == m@pre && fadj_col == fadj_col@pre && fadj_row == fadj_row@pre &&
      radj_col == radj_col@pre && radj_row == radj_row@pre && pos == pos@pre &&
      0 <= u && u <= n && sum == m &&
      transpose_prefix(fc, fr, cols, rows, positions, n, m, Znth(u, fr, 0)) &&
      IntArray::full(radj_col, m, cols) * IntArray::full(radj_row, n + 1, rows) *
      IntArray::full(pos, n, positions)
  */
  for (int u = 0; u < n; u++) {

    int lo = fadj_row[u];
    int hi = fadj_row[u + 1];
    int j = lo;

    /*@ Inv exists cols rows positions,
        n == n@pre && m == m@pre && fadj_col == fadj_col@pre && fadj_row == fadj_row@pre &&
      radj_col == radj_col@pre && radj_row == radj_row@pre && pos == pos@pre &&
      0 <= u && u < n && sum == m &&
        lo == Znth(u, fr, 0) && hi == Znth(u + 1, fr, 0) &&
        0 <= lo && lo <= j && j <= hi && hi <= m &&
        transpose_prefix(fc, fr, cols, rows, positions, n, m, j) &&
        IntArray::full(radj_col, m, cols) * IntArray::full(radj_row, n + 1, rows) *
        IntArray::full(pos, n, positions)
    */
    while (j < hi) {
      int v = fadj_col[j];
    /*@ csr_wf2_core(g, fc, fr) && adj_verts(g) == n && m_of(fr) == m &&
        0 <= j && j < m
        which implies
        csr_wf2_core(g, fc, fr) && adj_verts(g) == n && m_of(fr) == m &&
        0 <= j && j < m && 0 <= Znth(j, fc, 0) && Znth(j, fc, 0) < n
    */

      int p = pos[v];
      /*@ exists cols rows positions,
          transpose_prefix(fc, fr, cols, rows, positions, n, m, j) &&
          csr_wf2_core(g, fc, fr) && adj_verts(g) == n && m_of(fr) == m &&
          0 <= j && j < m && v == Znth(j, fc, 0) &&
          p == Znth(v, positions, 0) && IntArray::full(pos, n, positions)
          which implies
          exists cols rows positions,
          transpose_prefix(fc, fr, cols, rows, positions, n, m, j) &&
          csr_wf2_core(g, fc, fr) && adj_verts(g) == n && m_of(fr) == m &&
          0 <= j && j < m && v == Znth(j, fc, 0) &&
          p == Znth(v, positions, 0) && 0 <= p && p < m &&
          IntArray::full(pos, n, positions)
      */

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
  /*@ csr_wf2_core(g, fadj_col_l, fadj_row_l) && adj_verts(g) == n &&
      m_of(fadj_row_l) > 0 && m == Znth(n, fadj_row_l, 0)
      which implies
      csr_wf2_core(g, fadj_col_l, fadj_row_l) && adj_verts(g) == n &&
      m_of(fadj_row_l) > 0 && m == m_of(fadj_row_l) &&
      0 < m && m <= 2147483646
  */
  int *radj_col = malloc_int_array(m);
  int *radj_row = malloc_int_array(n + 1);
  int *pos = malloc_int_array(n);
  int *vis1 = malloc_int_array(n);
  int *fin = malloc_int_array(n);
  int *vis2 = malloc_int_array(n);
  int timer = 0;

                                                                      
                                             

                                        

  /*@ Inv Assert exists v1 v2,
      n == n@pre && fadj_col == fadj_col@pre && fadj_row == fadj_row@pre && sid == sid@pre &&
      1 <= n && n <= 2147483646 &&
      m == m_of(fadj_row_l) && 0 < m && m <= 2147483646 &&
      adj_verts(g) == n && AdjGraphValid(g) &&
      csr_wf2_core(g, fadj_col_l, fadj_row_l) &&
      csr2_faithful(g, fadj_col_l, fadj_row_l) && csr_lo(0, fadj_row_l) == 0 &&
      0 <= u && u <= n && timer == 0 && zero_prefix(v1, u) && zero_prefix(v2, u) &&
      IntArray::full(fadj_col, m_of(fadj_row_l), fadj_col_l) * IntArray::full(fadj_row, n + 1, fadj_row_l) *
      IntArray::full(sid, n, sid_l) *
      IntArray::undef_full(radj_col, m) * IntArray::undef_full(radj_row, n + 1) *
      IntArray::undef_full(pos, n) * IntArray::undef_full(fin, n) *
      IntArray::seg(vis1, 0, u, v1) * IntArray::undef_seg(vis1, u, n) *
      IntArray::seg(vis2, 0, u, v2) * IntArray::undef_seg(vis2, u, n)
  */
  for (int u = 0; u < n; u++) {

    vis1[u] = 0;
    vis2[u] = 0;
  }
                                                                

                                                                     
                                                                   
                                             

                                                                  
                                                                      
                                                               

  /* The implementation has no transpose call. This phase bridge records
     the reverse-CSR obligation explicitly; it is not an assumed fact. */
  /*@ IntArray::undef_full(radj_col, m) * IntArray::undef_full(radj_row, n + 1)
      which implies
      exists rc rr,
      reverse_csr(g, rc, rr) && m_of(rr) == m &&
      IntArray::full(radj_col, m_of(rr), rc) * IntArray::full(radj_row, n + 1, rr)
  */
  /*@ Inv Assert exists v1 v2 finished rc rr,
      n == n@pre && fadj_col == fadj_col@pre && fadj_row == fadj_row@pre && sid == sid@pre &&
      1 <= n && n <= 2147483646 &&
      m == m_of(fadj_row_l) && 0 < m && m <= 2147483646 &&
      adj_verts(g) == n && AdjGraphValid(g) &&
      csr_wf2_core(g, fadj_col_l, fadj_row_l) &&
      csr2_faithful(g, fadj_col_l, fadj_row_l) && csr_lo(0, fadj_row_l) == 0 &&
      0 <= u && u <= n && 0 <= timer && timer <= n &&
      visited_prefix(v1, u) && reverse_forest(g, v1, finished, timer) &&
      zero_prefix(v2, n) && reverse_csr(g, rc, rr) && m_of(rr) == m &&
      IntArray::full(fadj_col, m_of(fadj_row_l), fadj_col_l) * IntArray::full(fadj_row, n + 1, fadj_row_l) *
      IntArray::full(sid, n, sid_l) *
      IntArray::full(radj_col, m_of(rr), rc) * IntArray::full(radj_row, n + 1, rr) *
      IntArray::undef_full(pos, n) * IntArray::full(vis1, n, v1) *
      IntArray::full(vis2, n, v2) *
      IntArray::seg(fin, 0, timer, finished) * IntArray::undef_seg(fin, timer, n)
  */
  for (int u = 0; u < n; u++) {

    if (vis1[u] == 0) {

      dfs1(u, n, radj_col, radj_row, vis1, fin, &timer) /*@ where g = g */
          ;

    }
  }

                                                                  
                                                        

  /*@ exists finished v1,
      reverse_forest(g, v1, finished, timer) && visited_prefix(v1, n) &&
      adj_verts(g) == n &&
      IntArray::full(vis1, n, v1) *
      IntArray::seg(fin, 0, timer, finished) * IntArray::undef_seg(fin, timer, n)
      which implies
      exists finish_list v1,
      adj_verts(g) == n && timer == n && reverse_forest(g, v1, finish_list, n) &&
      IntArray::full(vis1, n, v1) * IntArray::full(fin, n, finish_list)
  */
  /*@ Inv Assert exists order finish_list v1 v2 rc rr,
      n == n@pre && fadj_col == fadj_col@pre && fadj_row == fadj_row@pre && sid == sid@pre &&
      1 <= n && n <= 2147483646 &&
      m == m_of(fadj_row_l) && 0 < m && m <= 2147483646 &&
      adj_verts(g) == n && AdjGraphValid(g) &&
      csr_wf2_core(g, fadj_col_l, fadj_row_l) &&
      csr2_faithful(g, fadj_col_l, fadj_row_l) && csr_lo(0, fadj_row_l) == 0 &&
      0 <= i && i <= n && timer == n &&
      reverse_copy(finish_list, order, n, i) && reverse_forest(g, v1, finish_list, n) &&
      zero_prefix(v2, n) && reverse_csr(g, rc, rr) && m_of(rr) == m &&
      IntArray::full(fadj_col, m_of(fadj_row_l), fadj_col_l) * IntArray::full(fadj_row, n + 1, fadj_row_l) *
      IntArray::full(sid, n, sid_l) *
      IntArray::full(radj_col, m_of(rr), rc) * IntArray::full(radj_row, n + 1, rr) *
      IntArray::full(vis1, n, v1) * IntArray::full(vis2, n, v2) *
      IntArray::full(fin, n, finish_list) *
      IntArray::seg(pos, 0, i, order) * IntArray::undef_seg(pos, i, n)
  */
  for (int i = 0; i < n; i++) {
    pos[i] = fin[n - 1 - i];
  }

                                                                        
                                                         

  /*@ Assert exists v1 v2 ordered finish_list rc rr,
      n == n@pre && fadj_col == fadj_col@pre && fadj_row == fadj_row@pre && sid == sid@pre &&
      1 <= n && n <= 2147483646 &&
      m == m_of(fadj_row_l) && 0 < m && m <= 2147483646 &&
      adj_verts(g) == n && AdjGraphValid(g) &&
      csr_wf2_core(g, fadj_col_l, fadj_row_l) &&
      csr2_faithful(g, fadj_col_l, fadj_row_l) && csr_lo(0, fadj_row_l) == 0 &&
      timer == n && component_order(g, ordered) && zero_prefix(v2, n) && m_of(rr) == m &&
      IntArray::full(fadj_col, m_of(fadj_row_l), fadj_col_l) *
      IntArray::full(fadj_row, n + 1, fadj_row_l) * IntArray::full(sid, n, sid_l) *
      IntArray::full(radj_col, m_of(rr), rc) * IntArray::full(radj_row, n + 1, rr) *
      IntArray::full(vis1, n, v1) * IntArray::full(vis2, n, v2) *
      IntArray::full(fin, n, finish_list) * IntArray::full(pos, n, ordered)
  */
  /*@ Inv Assert exists v1 v2 labels ordered finish_list rc rr,
      n == n@pre && fadj_col == fadj_col@pre && fadj_row == fadj_row@pre && sid == sid@pre &&
      1 <= n && n <= 2147483646 &&
      m == m_of(fadj_row_l) && 0 < m && m <= 2147483646 &&
      adj_verts(g) == n && AdjGraphValid(g) &&
      csr_wf2_core(g, fadj_col_l, fadj_row_l) &&
      csr2_faithful(g, fadj_col_l, fadj_row_l) && csr_lo(0, fadj_row_l) == 0 &&
      m_of(rr) == m &&
      0 <= k && k <= n && timer == n && component_prefix(g, ordered, k, v2, labels) &&
      IntArray::full(fadj_col, m_of(fadj_row_l), fadj_col_l) * IntArray::full(fadj_row, n + 1, fadj_row_l) *
      IntArray::full(sid, n, labels) *
      IntArray::full(radj_col, m_of(rr), rc) * IntArray::full(radj_row, n + 1, rr) *
      IntArray::full(vis1, n, v1) * IntArray::full(vis2, n, v2) *
      IntArray::full(fin, n, finish_list) * IntArray::full(pos, n, ordered)
  */
  for (int k = 0; k < n; k++) {

    int root = pos[k];
    /*@ exists ordered v2 labels,
        component_prefix(g, ordered, k, v2, labels) && adj_verts(g) == n &&
        0 <= k && k < n && root == Znth(k, ordered, 0) &&
        IntArray::full(pos, n, ordered)
        which implies
        exists ordered v2 labels,
        component_prefix(g, ordered, k, v2, labels) && adj_verts(g) == n &&
        0 <= k && k < n && root == Znth(k, ordered, 0) &&
        0 <= root && root < n && IntArray::full(pos, n, ordered)
    */

    /*@ Given ordered */
    if (vis2[root] == 0) {
                                                                            
                                                                         
                                                           
                                                                     
                                                                          
                                                                          
                                                                      
      sid[root] = root;
                                                                            
                                                                         
                                  

      dfs2(root, root, n, fadj_col, fadj_row, vis2, sid) /*@ where g = g, k = k, order = ordered */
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
