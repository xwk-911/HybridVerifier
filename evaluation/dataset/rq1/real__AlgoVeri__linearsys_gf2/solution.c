
/*@ Extern Coq
  (GFState : Z -> Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> Prop)
  (GFColumnZero : Z -> list Z -> Z -> Z -> Z -> Prop)
  (GFSearch : Z -> Z -> list Z -> Z -> Z -> Z -> Prop)
  (GFSwapPrefix : Z -> Z -> list Z -> list Z -> Z -> Z -> Z -> Prop)
  (GFEliminating : Z -> Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Prop)
  (GFXorPrefix : Z -> Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Prop)
  (GFFinal : Z -> Z -> list Z -> list Z -> list Z -> list Z -> Prop)
  (GFZeroList : list Z -> Prop)
  (GFRowChoice : Z -> list Z -> Z -> Z -> Prop)
  (GFExtracted : Z -> Z -> list Z -> list Z -> list Z -> Z -> Prop)
  (Inputs : Z -> Z -> list Z -> list Z -> Prop)
  (Binary : list Z -> Prop)
  (Answer : Z -> Z -> list Z -> list Z -> list Z -> Z -> Prop)
*/
/*@ Import Coq Require Import PVbenchAlgoVeri.AlgoVeri.linearsys_gf2.rocq.spec_lib */
/*@ Import Coq Require Import PVbenchAlgoVeri.AlgoVeri.linearsys_gf2.rocq.annotation_lib */

#include <stdbool.h>

int algoveri_linearsys_gf2(int rows, int cols, int *matrix, int *rhs, int *solution)
/*@ With (mm : list Z) (bb : list Z)
 Require 1 <= rows && rows <= 100 && 1 <= cols && cols <= 100 && Inputs(rows,cols,mm,bb) &&
 IntArray::full(matrix,rows*cols,mm) * IntArray::full(rhs,rows,bb) * IntArray::undef_full(solution,cols)
 Ensure exists (mat : list Z) (rr : list Z) (ss : list Z),
 Zlength(mat) == rows*cols && Zlength(rr) == rows && Zlength(ss) == cols &&
 Binary(mat) && Binary(rr) && Binary(ss) && Answer(rows,cols,mm,bb,ss,__return) &&
 IntArray::full(matrix,rows*cols,mat) * IntArray::full(rhs,rows,rr) * IntArray::full(solution,cols,ss) */
{
    int rank = 0;
    /*@ Inv Assert
      exists (a : list Z) (b : list Z),
      1 <= rows && rows <= 100 && 1 <= cols && cols <= 100 && 0 <= rank && rank <= rows && 0 <= col && col <= cols &&
      GFState(rows,cols,mm,bb,a,b,rank,col) &&
      IntArray::full(matrix,rows*cols,a) * IntArray::full(rhs,rows,b) * IntArray::undef_full(solution,cols) */
    for (int col = 0; col < cols && rank < rows; col++) {
        int pivot = -1;
        /*@ Inv Assert
          exists (a : list Z) (b : list Z),
          1 <= rows && rows <= 100 && 1 <= cols && cols <= 100 && 0 <= rank && rank < rows && 0 <= col && col < cols && rank <= r && r <= rows && pivot == -1 &&
          GFState(rows,cols,mm,bb,a,b,rank,col) && GFColumnZero(cols,a,rank,r,col) &&
          IntArray::full(matrix,rows*cols,a) * IntArray::full(rhs,rows,b) * IntArray::undef_full(solution,cols) */
        for (int r = rank; r < rows; r++) {
            /*@ 1 <= cols && 0 <= r && r < rows && 0 <= col && col < cols
                which implies 1 <= cols && 0 <= r && r < rows && 0 <= col && col < cols &&
                0 <= r*cols+col && r*cols+col < rows*cols */
            if (matrix[r * cols + col] & 1) {
                pivot = r;
                break;
            }
        }
        /*@ Assert
          exists (a : list Z) (b : list Z),
          1 <= rows && rows <= 100 && 1 <= cols && cols <= 100 && 0 <= rank && rank < rows && 0 <= col && col < cols && -1 <= pivot && pivot < rows &&
          GFState(rows,cols,mm,bb,a,b,rank,col) && GFSearch(rows,cols,a,rank,col,pivot) &&
          IntArray::full(matrix,rows*cols,a) * IntArray::full(rhs,rows,b) * IntArray::undef_full(solution,cols) */
        if (pivot < 0) continue;
        /*@ Inv Assert
          exists (old : list Z) (a : list Z) (b : list Z),
          1 <= rows && rows <= 100 && 1 <= cols && cols <= 100 && 0 <= rank && rank < rows && 0 <= col && col < cols && rank <= pivot && pivot < rows && 0 <= c && c <= cols &&
          GFState(rows,cols,mm,bb,old,b,rank,col) && GFSearch(rows,cols,old,rank,col,pivot) &&
          GFSwapPrefix(rows,cols,old,a,rank,pivot,c) &&
          IntArray::full(matrix,rows*cols,a) * IntArray::full(rhs,rows,b) * IntArray::undef_full(solution,cols) */
        for (int c = 0; c < cols; c++) {
            /*@ 1 <= cols && 0 <= rank && rank < rows && 0 <= c && c < cols && 0 <= pivot && pivot < rows && 0 <= c && c < cols
                which implies 1 <= cols && 0 <= rank && rank < rows && 0 <= c && c < cols && 0 <= pivot && pivot < rows && 0 <= c && c < cols &&
                0 <= rank*cols+c && rank*cols+c < rows*cols && 0 <= pivot*cols+c && pivot*cols+c < rows*cols */
            int tmp = matrix[rank * cols + c];
            matrix[rank * cols + c] = matrix[pivot * cols + c];
            matrix[pivot * cols + c] = tmp;
        }
        int tmp_rhs = rhs[rank];
        rhs[rank] = rhs[pivot];
        rhs[pivot] = tmp_rhs;
        /*@ Inv Assert
          exists (a : list Z) (b : list Z),
          1 <= rows && rows <= 100 && 1 <= cols && cols <= 100 && 0 <= rank && rank < rows && 0 <= col && col < cols && rank <= pivot && pivot < rows &&
          0 <= tmp_rhs && tmp_rhs <= 1 && 0 <= r && r <= rows &&
          GFEliminating(rows,cols,mm,bb,a,b,rank,col,r) &&
          IntArray::full(matrix,rows*cols,a) * IntArray::full(rhs,rows,b) * IntArray::undef_full(solution,cols) */
        for (int r = 0; r < rows; r++) {
            /*@ 1 <= cols && 0 <= r && r < rows && 0 <= col && col < cols && 0 <= rank && rank < rows && 0 <= col && col < cols
                which implies 1 <= cols && 0 <= r && r < rows && 0 <= col && col < cols && 0 <= rank && rank < rows && 0 <= col && col < cols &&
                0 <= r*cols+col && r*cols+col < rows*cols && 0 <= rank*cols+col && rank*cols+col < rows*cols */
            if (r != rank && (matrix[r * cols + col] & 1)) {
            /*@ Inv Assert
              exists (old : list Z) (a : list Z) (b : list Z),
              1 <= rows && rows <= 100 && 1 <= cols && cols <= 100 && 0 <= rank && rank < rows && 0 <= col && col < cols && rank <= pivot && pivot < rows &&
              0 <= tmp_rhs && tmp_rhs <= 1 && 0 <= r && r < rows && r != rank && col <= c && c <= cols &&
              GFEliminating(rows,cols,mm,bb,old,b,rank,col,r) && Znth(r*cols+col,old,0) == 1 &&
              GFXorPrefix(rows,cols,old,a,rank,r,col,c) &&
              IntArray::full(matrix,rows*cols,a) * IntArray::full(rhs,rows,b) * IntArray::undef_full(solution,cols) */
            for (int c = col; c < cols; c++) {
                /*@ 1 <= cols && 0 <= r && r < rows && 0 <= c && c < cols && 0 <= rank && rank < rows && 0 <= c && c < cols
                    which implies 1 <= cols && 0 <= r && r < rows && 0 <= c && c < cols && 0 <= rank && rank < rows && 0 <= c && c < cols &&
                    0 <= r*cols+c && r*cols+c < rows*cols && 0 <= rank*cols+c && rank*cols+c < rows*cols */
                matrix[r * cols + c] ^= matrix[rank * cols + c];
            }
            rhs[r] ^= rhs[rank];
            }
        }
        rank++;
    }
    /*@ Assert
      exists (a : list Z) (b : list Z),
      1 <= rows && rows <= 100 && 1 <= cols && cols <= 100 && 0 <= rank && rank <= rows && GFFinal(rows,cols,mm,bb,a,b) &&
      IntArray::full(matrix,rows*cols,a) * IntArray::full(rhs,rows,b) * IntArray::undef_full(solution,cols) */
    /*@ Inv Assert
      exists (a : list Z) (b : list Z) (s : list Z),
      1 <= rows && rows <= 100 && 1 <= cols && cols <= 100 && 0 <= rank && rank <= rows && 0 <= i && i <= cols &&
      GFFinal(rows,cols,mm,bb,a,b) && Zlength(s) == i && Binary(s) && GFZeroList(s) &&
      IntArray::full(matrix,rows*cols,a) * IntArray::full(rhs,rows,b) * IntArray::seg(solution,0,i,s) * IntArray::undef_seg(solution,i,cols) */
    for (int i = 0; i < cols; i++) solution[i] = 0;
    /*@ Inv Assert
      exists (a : list Z) (b : list Z) (s : list Z),
      1 <= rows && rows <= 100 && 1 <= cols && cols <= 100 && 0 <= rank && rank <= rows && 0 <= r && r <= rows &&
      GFFinal(rows,cols,mm,bb,a,b) && GFExtracted(rows,cols,a,b,s,r) &&
      IntArray::full(matrix,rows*cols,a) * IntArray::full(rhs,rows,b) * IntArray::full(solution,cols,s) */
    for (int r = 0; r < rows; r++) {
        int pivot_col = -1;
        /*@ Inv Assert
          exists (a : list Z) (b : list Z) (s : list Z),
          1 <= rows && rows <= 100 && 1 <= cols && cols <= 100 && 0 <= rank && rank <= rows && 0 <= r && r < rows &&
          0 <= c && c <= cols && pivot_col == -1 &&
          GFFinal(rows,cols,mm,bb,a,b) && GFExtracted(rows,cols,a,b,s,r) &&
          (forall (j : Z), 0 <= j && j < c => Znth(r*cols+j,a,0) == 0) &&
          IntArray::full(matrix,rows*cols,a) * IntArray::full(rhs,rows,b) * IntArray::full(solution,cols,s) */
        for (int c = 0; c < cols; c++) {
            /*@ 1 <= cols && 0 <= r && r < rows && 0 <= c && c < cols
                which implies 1 <= cols && 0 <= r && r < rows && 0 <= c && c < cols &&
                0 <= r*cols+c && r*cols+c < rows*cols */
            if (matrix[r * cols + c] & 1) {
                pivot_col = c;
                break;
            }
        }
        /*@ Assert
          exists (a : list Z) (b : list Z) (s : list Z),
          1 <= rows && rows <= 100 && 1 <= cols && cols <= 100 && 0 <= rank && rank <= rows && 0 <= r && r < rows && -1 <= pivot_col && pivot_col < cols &&
          GFFinal(rows,cols,mm,bb,a,b) && GFExtracted(rows,cols,a,b,s,r) && GFRowChoice(cols,a,r,pivot_col) &&
          IntArray::full(matrix,rows*cols,a) * IntArray::full(rhs,rows,b) * IntArray::full(solution,cols,s) */
        if (pivot_col < 0 && (rhs[r] & 1)) return 0;
        if (pivot_col >= 0) solution[pivot_col] = rhs[r] & 1;
    }
    return 1;
}
