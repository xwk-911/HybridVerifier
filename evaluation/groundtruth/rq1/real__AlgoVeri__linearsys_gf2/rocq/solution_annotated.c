#include <stdbool.h>

/*@ Extern Coq (PivotMap :: *) (Matrix :: *) */
/*@ Extern Coq (Inputs : Z -> Z -> list Z -> list Z -> Prop)
 (Binary : list Z -> Prop)
 (Answer : Z -> Z -> list Z -> list Z -> list Z -> Z -> Prop)
 (Gauss : Z -> Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> PivotMap -> Prop)
 (Finished : Z -> Z -> list Z -> list Z -> list Z -> list Z -> Z -> PivotMap -> Prop)
 (Eliminating : Z -> Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> PivotMap -> Z -> Prop)
 (OutputState : Z -> Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Z -> PivotMap -> Z -> Prop)
 (SwapProgress : Z -> Z -> Matrix -> Matrix -> Z -> Z -> Z -> Prop)
 (AddProgress : Z -> Z -> Matrix -> Matrix -> Z -> Z -> Z -> Z -> Prop)
 (ReadMatrix : Z -> list Z -> Matrix)
 (ColumnZero : Z -> list Z -> Z -> Z -> Z -> Prop)
 (RowZero : Z -> list Z -> Z -> Z -> Prop)
 (Zeros : Z -> list Z) */
/*@ Import Coq Require Import PVbenchAlgoVeri.AlgoVeri.linearsys_gf2.rocq.spec_lib */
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
/*@ Inv exists (mat : list Z) (rr : list Z) (pp : PivotMap), rows == rows@pre && cols == cols@pre && matrix == matrix@pre && rhs == rhs@pre && solution == solution@pre &&
1 <= rows && rows <= 100 && 1 <= cols && cols <= 100 && Inputs(rows,cols,mm,bb) &&
0 <= rank && rank <= rows && 0 <= col && col <= cols && Gauss(rows,cols,mm,bb,mat,rr,rank,col,pp) && Zlength(mat) == rows*cols && Binary(mat) && Zlength(rr) == rows && Binary(rr) &&
IntArray::full(matrix,rows*cols,mat) * IntArray::full(rhs,rows,rr) * IntArray::undef_full(solution,cols) */
    for (int col = 0; col < cols && rank < rows; col++) {
/*@ Given mat rr pp */
        int pivot = -1;
/*@ Inv rows == rows@pre && cols == cols@pre && matrix == matrix@pre && rhs == rhs@pre && solution == solution@pre &&
1 <= rows && rows <= 100 && 1 <= cols && cols <= 100 && Inputs(rows,cols,mm,bb) &&
0 <= rank && rank < rows && 0 <= col && col < cols && rank <= r && r <= rows && pivot == -1 &&
Gauss(rows,cols,mm,bb,mat,rr,rank,col,pp) && ColumnZero(cols,mat,col,rank,r) && Zlength(mat) == rows*cols && Binary(mat) && Zlength(rr) == rows && Binary(rr) &&
IntArray::full(matrix,rows*cols,mat) * IntArray::full(rhs,rows,rr) * IntArray::undef_full(solution,cols) */
        for (int r = rank; r < rows; r++) {
/*@ Assert rows == rows@pre && cols == cols@pre && matrix == matrix@pre && rhs == rhs@pre && solution == solution@pre &&
1 <= rows && rows <= 100 && 1 <= cols && cols <= 100 && Inputs(rows,cols,mm,bb) &&
0 <= rank && rank < rows && 0 <= col && col < cols && rank <= r && r < rows && pivot == -1 && 0 <= r*cols+col && r*cols+col < rows*cols &&
Gauss(rows,cols,mm,bb,mat,rr,rank,col,pp) && ColumnZero(cols,mat,col,rank,r) && Zlength(mat) == rows*cols && Binary(mat) && Zlength(rr) == rows && Binary(rr) &&
IntArray::full(matrix,rows*cols,mat) * IntArray::full(rhs,rows,rr) * IntArray::undef_full(solution,cols) */

            if (matrix[r * cols + col] & 1) {
                pivot = r;
                break;
            }
        }
/*@ Assert rows == rows@pre && cols == cols@pre && matrix == matrix@pre && rhs == rhs@pre && solution == solution@pre &&
1 <= rows && rows <= 100 && 1 <= cols && cols <= 100 && Inputs(rows,cols,mm,bb) &&
0 <= rank && rank < rows && 0 <= col && col < cols && Gauss(rows,cols,mm,bb,mat,rr,rank,col,pp) &&
((pivot == -1 && ColumnZero(cols,mat,col,rank,rows)) ||
(rank <= pivot && pivot < rows && Znth(pivot*cols+col,mat,0) == 1)) && Zlength(mat) == rows*cols && Binary(mat) && Zlength(rr) == rows && Binary(rr) &&
IntArray::full(matrix,rows*cols,mat) * IntArray::full(rhs,rows,rr) * IntArray::undef_full(solution,cols) */
        if (pivot < 0) continue;
/*@ Inv exists (swapped : list Z), rows == rows@pre && cols == cols@pre && matrix == matrix@pre && rhs == rhs@pre && solution == solution@pre &&
1 <= rows && rows <= 100 && 1 <= cols && cols <= 100 && Inputs(rows,cols,mm,bb) &&
0 <= rank && rank < rows && 0 <= col && col < cols && rank <= pivot && pivot < rows && 0 <= c && c <= cols &&
Gauss(rows,cols,mm,bb,mat,rr,rank,col,pp) && Znth(pivot*cols+col,mat,0) == 1 && Zlength(swapped) == rows*cols && Binary(swapped) &&
SwapProgress(rows,cols,ReadMatrix(cols,mat),ReadMatrix(cols,swapped),rank,pivot,c) && Zlength(swapped) == rows*cols && Binary(swapped) && Zlength(rr) == rows && Binary(rr) &&
IntArray::full(matrix,rows*cols,swapped) * IntArray::full(rhs,rows,rr) * IntArray::undef_full(solution,cols) */
        for (int c = 0; c < cols; c++) {
/*@ Given swapped */
/*@ Assert rows == rows@pre && cols == cols@pre && matrix == matrix@pre && rhs == rhs@pre && solution == solution@pre &&
1 <= rows && rows <= 100 && 1 <= cols && cols <= 100 && Inputs(rows,cols,mm,bb) &&
0 <= rank && rank < rows && 0 <= col && col < cols && rank <= pivot && pivot < rows && 0 <= c && c < cols &&
0 <= rank*cols+c && rank*cols+c < rows*cols && 0 <= pivot*cols+c && pivot*cols+c < rows*cols &&
Gauss(rows,cols,mm,bb,mat,rr,rank,col,pp) && Znth(pivot*cols+col,mat,0) == 1 &&
SwapProgress(rows,cols,ReadMatrix(cols,mat),ReadMatrix(cols,swapped),rank,pivot,c) && Zlength(swapped) == rows*cols && Binary(swapped) && Zlength(rr) == rows && Binary(rr) &&
IntArray::full(matrix,rows*cols,swapped) * IntArray::full(rhs,rows,rr) * IntArray::undef_full(solution,cols) */
            int tmp = matrix[rank * cols + c];
            matrix[rank * cols + c] = matrix[pivot * cols + c];
            matrix[pivot * cols + c] = tmp;
        }
/*@ Assert exists (swapped : list Z), rows == rows@pre && cols == cols@pre && matrix == matrix@pre && rhs == rhs@pre && solution == solution@pre &&
1 <= rows && rows <= 100 && 1 <= cols && cols <= 100 && Inputs(rows,cols,mm,bb) &&
0 <= rank && rank < rows && 0 <= col && col < cols && rank <= pivot && pivot < rows &&
Gauss(rows,cols,mm,bb,mat,rr,rank,col,pp) && Znth(pivot*cols+col,mat,0) == 1 && Zlength(swapped) == rows*cols && Binary(swapped) &&
SwapProgress(rows,cols,ReadMatrix(cols,mat),ReadMatrix(cols,swapped),rank,pivot,cols) && Zlength(swapped) == rows*cols && Binary(swapped) && Zlength(rr) == rows && Binary(rr) &&
IntArray::full(matrix,rows*cols,swapped) * IntArray::full(rhs,rows,rr) * IntArray::undef_full(solution,cols) */
/*@ Given swapped */
        int tmp_rhs = rhs[rank];
        rhs[rank] = rhs[pivot];
        rhs[pivot] = tmp_rhs;
/*@ Inv exists (elmat : list Z) (elrhs : list Z), rows == rows@pre && cols == cols@pre && matrix == matrix@pre && rhs == rhs@pre && solution == solution@pre &&
1 <= rows && rows <= 100 && 1 <= cols && cols <= 100 && Inputs(rows,cols,mm,bb) &&
0 <= rank && rank < rows && 0 <= col && col < cols && rank <= pivot && pivot < rows && 0 <= tmp_rhs && tmp_rhs <= 1 && 0 <= r && r <= rows &&
Eliminating(rows,cols,mm,bb,elmat,elrhs,rank,col,pp,r) && Gauss(rows,cols,mm,bb,mat,rr,rank,col,pp) && Znth(pivot*cols+col,mat,0) == 1 && Zlength(mat) == rows*cols && Binary(mat) && Zlength(rr) == rows && Binary(rr) && Zlength(swapped) == rows*cols && Binary(swapped) && SwapProgress(rows,cols,ReadMatrix(cols,mat),ReadMatrix(cols,swapped),rank,pivot,cols) && Zlength(elmat) == rows*cols && Binary(elmat) && Zlength(elrhs) == rows && Binary(elrhs) &&
IntArray::full(matrix,rows*cols,elmat) * IntArray::full(rhs,rows,elrhs) * IntArray::undef_full(solution,cols) */
        for (int r = 0; r < rows; r++) {
/*@ Given elmat elrhs */
/*@ Assert rows == rows@pre && cols == cols@pre && matrix == matrix@pre && rhs == rhs@pre && solution == solution@pre &&
1 <= rows && rows <= 100 && 1 <= cols && cols <= 100 && Inputs(rows,cols,mm,bb) &&
0 <= rank && rank < rows && 0 <= col && col < cols && rank <= pivot && pivot < rows && 0 <= tmp_rhs && tmp_rhs <= 1 && 0 <= r && r < rows &&
0 <= r*cols+col && r*cols+col < rows*cols &&
Eliminating(rows,cols,mm,bb,elmat,elrhs,rank,col,pp,r) && Gauss(rows,cols,mm,bb,mat,rr,rank,col,pp) && Znth(pivot*cols+col,mat,0) == 1 && Zlength(mat) == rows*cols && Binary(mat) && Zlength(rr) == rows && Binary(rr) && Zlength(swapped) == rows*cols && Binary(swapped) && SwapProgress(rows,cols,ReadMatrix(cols,mat),ReadMatrix(cols,swapped),rank,pivot,cols) && Zlength(elmat) == rows*cols && Binary(elmat) && Zlength(elrhs) == rows && Binary(elrhs) &&
IntArray::full(matrix,rows*cols,elmat) * IntArray::full(rhs,rows,elrhs) * IntArray::undef_full(solution,cols) */
            if (r != rank && (matrix[r * cols + col] & 1)) {
/*@ Inv exists (added : list Z), rows == rows@pre && cols == cols@pre && matrix == matrix@pre && rhs == rhs@pre && solution == solution@pre &&
1 <= rows && rows <= 100 && 1 <= cols && cols <= 100 && Inputs(rows,cols,mm,bb) &&
0 <= rank && rank < rows && 0 <= col && col < cols && rank <= pivot && pivot < rows && 0 <= tmp_rhs && tmp_rhs <= 1 && 0 <= r && r < rows && r != rank && col <= c && c <= cols &&
Eliminating(rows,cols,mm,bb,elmat,elrhs,rank,col,pp,r) && Znth(r*cols+col,elmat,0) == 1 &&
Zlength(added) == rows*cols && Binary(added) &&
AddProgress(rows,cols,ReadMatrix(cols,elmat),ReadMatrix(cols,added),r,rank,col,c) && Gauss(rows,cols,mm,bb,mat,rr,rank,col,pp) && Znth(pivot*cols+col,mat,0) == 1 && Zlength(mat) == rows*cols && Binary(mat) && Zlength(rr) == rows && Binary(rr) && Zlength(swapped) == rows*cols && Binary(swapped) && SwapProgress(rows,cols,ReadMatrix(cols,mat),ReadMatrix(cols,swapped),rank,pivot,cols) && Zlength(added) == rows*cols && Binary(added) && Zlength(elrhs) == rows && Binary(elrhs) &&
IntArray::full(matrix,rows*cols,added) * IntArray::full(rhs,rows,elrhs) * IntArray::undef_full(solution,cols) */
            for (int c = col; c < cols; c++) {
/*@ Given added */
/*@ Assert rows == rows@pre && cols == cols@pre && matrix == matrix@pre && rhs == rhs@pre && solution == solution@pre &&
1 <= rows && rows <= 100 && 1 <= cols && cols <= 100 && Inputs(rows,cols,mm,bb) &&
0 <= rank && rank < rows && 0 <= col && col < cols && rank <= pivot && pivot < rows && 0 <= tmp_rhs && tmp_rhs <= 1 && 0 <= r && r < rows && r != rank && col <= c && c < cols &&
0 <= r*cols+c && r*cols+c < rows*cols && 0 <= rank*cols+c && rank*cols+c < rows*cols &&
Eliminating(rows,cols,mm,bb,elmat,elrhs,rank,col,pp,r) && Znth(r*cols+col,elmat,0) == 1 &&
AddProgress(rows,cols,ReadMatrix(cols,elmat),ReadMatrix(cols,added),r,rank,col,c) && Gauss(rows,cols,mm,bb,mat,rr,rank,col,pp) && Znth(pivot*cols+col,mat,0) == 1 && Zlength(mat) == rows*cols && Binary(mat) && Zlength(rr) == rows && Binary(rr) && Zlength(swapped) == rows*cols && Binary(swapped) && SwapProgress(rows,cols,ReadMatrix(cols,mat),ReadMatrix(cols,swapped),rank,pivot,cols) && Zlength(added) == rows*cols && Binary(added) && Zlength(elrhs) == rows && Binary(elrhs) &&
IntArray::full(matrix,rows*cols,added) * IntArray::full(rhs,rows,elrhs) * IntArray::undef_full(solution,cols) */
                matrix[r * cols + c] ^= matrix[rank * cols + c];
            }
/*@ Assert exists (added : list Z), rows == rows@pre && cols == cols@pre && matrix == matrix@pre && rhs == rhs@pre && solution == solution@pre &&
1 <= rows && rows <= 100 && 1 <= cols && cols <= 100 && Inputs(rows,cols,mm,bb) &&
0 <= rank && rank < rows && 0 <= col && col < cols && rank <= pivot && pivot < rows && 0 <= tmp_rhs && tmp_rhs <= 1 && 0 <= r && r < rows && r != rank &&
Eliminating(rows,cols,mm,bb,elmat,elrhs,rank,col,pp,r) && Znth(r*cols+col,elmat,0) == 1 &&
Zlength(added) == rows*cols && Binary(added) &&
AddProgress(rows,cols,ReadMatrix(cols,elmat),ReadMatrix(cols,added),r,rank,col,cols) && Gauss(rows,cols,mm,bb,mat,rr,rank,col,pp) && Znth(pivot*cols+col,mat,0) == 1 && Zlength(mat) == rows*cols && Binary(mat) && Zlength(rr) == rows && Binary(rr) && Zlength(swapped) == rows*cols && Binary(swapped) && SwapProgress(rows,cols,ReadMatrix(cols,mat),ReadMatrix(cols,swapped),rank,pivot,cols) && Zlength(added) == rows*cols && Binary(added) && Zlength(elrhs) == rows && Binary(elrhs) &&
IntArray::full(matrix,rows*cols,added) * IntArray::full(rhs,rows,elrhs) * IntArray::undef_full(solution,cols) */
            rhs[r] ^= rhs[rank];
            }
        }
/*@ Assert exists (elmat : list Z) (elrhs : list Z), rows == rows@pre && cols == cols@pre && matrix == matrix@pre && rhs == rhs@pre && solution == solution@pre &&
1 <= rows && rows <= 100 && 1 <= cols && cols <= 100 && Inputs(rows,cols,mm,bb) &&
0 <= rank && rank < rows && 0 <= col && col < cols && rank <= pivot && pivot < rows && 0 <= tmp_rhs && tmp_rhs <= 1 &&
Eliminating(rows,cols,mm,bb,elmat,elrhs,rank,col,pp,rows) && Gauss(rows,cols,mm,bb,mat,rr,rank,col,pp) && Znth(pivot*cols+col,mat,0) == 1 && Zlength(mat) == rows*cols && Binary(mat) && Zlength(rr) == rows && Binary(rr) && Zlength(swapped) == rows*cols && Binary(swapped) && SwapProgress(rows,cols,ReadMatrix(cols,mat),ReadMatrix(cols,swapped),rank,pivot,cols) && Zlength(elmat) == rows*cols && Binary(elmat) && Zlength(elrhs) == rows && Binary(elrhs) &&
IntArray::full(matrix,rows*cols,elmat) * IntArray::full(rhs,rows,elrhs) * IntArray::undef_full(solution,cols) */
        rank++;
    }
/*@ Assert exists (finalmat : list Z) (finalrhs : list Z) (pivots : PivotMap), rows == rows@pre && cols == cols@pre && matrix == matrix@pre && rhs == rhs@pre && solution == solution@pre &&
1 <= rows && rows <= 100 && 1 <= cols && cols <= 100 && Inputs(rows,cols,mm,bb) &&
0 <= rank && rank <= rows && Finished(rows,cols,mm,bb,finalmat,finalrhs,rank,pivots) && Zlength(finalmat) == rows*cols && Binary(finalmat) && Zlength(finalrhs) == rows && Binary(finalrhs) &&
IntArray::full(matrix,rows*cols,finalmat) * IntArray::full(rhs,rows,finalrhs) * IntArray::undef_full(solution,cols) */
/*@ Given finalmat finalrhs pivots */
/*@ Inv rows == rows@pre && cols == cols@pre && matrix == matrix@pre && rhs == rhs@pre && solution == solution@pre &&
1 <= rows && rows <= 100 && 1 <= cols && cols <= 100 && Inputs(rows,cols,mm,bb) &&
0 <= rank && rank <= rows && Finished(rows,cols,mm,bb,finalmat,finalrhs,rank,pivots) && 0 <= i && i <= cols && Zlength(finalmat) == rows*cols && Binary(finalmat) && Zlength(finalrhs) == rows && Binary(finalrhs) &&
IntArray::full(matrix,rows*cols,finalmat) * IntArray::full(rhs,rows,finalrhs) * IntArray::full(solution,i,Zeros(i)) * IntArray::undef_seg(solution,i,cols) */
    for (int i = 0; i < cols; i++) solution[i] = 0;
/*@ Assert rows == rows@pre && cols == cols@pre && matrix == matrix@pre && rhs == rhs@pre && solution == solution@pre &&
1 <= rows && rows <= 100 && 1 <= cols && cols <= 100 && Inputs(rows,cols,mm,bb) &&
0 <= rank && rank <= rows && Finished(rows,cols,mm,bb,finalmat,finalrhs,rank,pivots) && Zlength(finalmat) == rows*cols && Binary(finalmat) && Zlength(finalrhs) == rows && Binary(finalrhs) &&
IntArray::full(matrix,rows*cols,finalmat) * IntArray::full(rhs,rows,finalrhs) * IntArray::full(solution,cols,Zeros(cols)) */
/*@ Inv exists (ss : list Z), rows == rows@pre && cols == cols@pre && matrix == matrix@pre && rhs == rhs@pre && solution == solution@pre &&
1 <= rows && rows <= 100 && 1 <= cols && cols <= 100 && Inputs(rows,cols,mm,bb) &&
0 <= rank && rank <= rows && Finished(rows,cols,mm,bb,finalmat,finalrhs,rank,pivots) && 0 <= r && r <= rows &&
OutputState(rows,cols,mm,bb,finalmat,finalrhs,ss,rank,pivots,r) && Zlength(finalmat) == rows*cols && Binary(finalmat) && Zlength(finalrhs) == rows && Binary(finalrhs) &&
IntArray::full(matrix,rows*cols,finalmat) * IntArray::full(rhs,rows,finalrhs) * IntArray::full(solution,cols,ss) */
    for (int r = 0; r < rows; r++) {
/*@ Given ss */
        int pivot_col = -1;
/*@ Inv rows == rows@pre && cols == cols@pre && matrix == matrix@pre && rhs == rhs@pre && solution == solution@pre &&
1 <= rows && rows <= 100 && 1 <= cols && cols <= 100 && Inputs(rows,cols,mm,bb) &&
0 <= rank && rank <= rows && Finished(rows,cols,mm,bb,finalmat,finalrhs,rank,pivots) && 0 <= r && r < rows && 0 <= c && c <= cols && pivot_col == -1 &&
OutputState(rows,cols,mm,bb,finalmat,finalrhs,ss,rank,pivots,r) && RowZero(cols,finalmat,r,c) && Zlength(finalmat) == rows*cols && Binary(finalmat) && Zlength(finalrhs) == rows && Binary(finalrhs) &&
IntArray::full(matrix,rows*cols,finalmat) * IntArray::full(rhs,rows,finalrhs) * IntArray::full(solution,cols,ss) */
        for (int c = 0; c < cols; c++) {
/*@ Assert rows == rows@pre && cols == cols@pre && matrix == matrix@pre && rhs == rhs@pre && solution == solution@pre &&
1 <= rows && rows <= 100 && 1 <= cols && cols <= 100 && Inputs(rows,cols,mm,bb) &&
0 <= rank && rank <= rows && Finished(rows,cols,mm,bb,finalmat,finalrhs,rank,pivots) && 0 <= r && r < rows && 0 <= c && c < cols && pivot_col == -1 &&
0 <= r*cols+c && r*cols+c < rows*cols &&
OutputState(rows,cols,mm,bb,finalmat,finalrhs,ss,rank,pivots,r) && RowZero(cols,finalmat,r,c) && Zlength(finalmat) == rows*cols && Binary(finalmat) && Zlength(finalrhs) == rows && Binary(finalrhs) &&
IntArray::full(matrix,rows*cols,finalmat) * IntArray::full(rhs,rows,finalrhs) * IntArray::full(solution,cols,ss) */
            if (matrix[r * cols + c] & 1) {
                pivot_col = c;
                break;
            }
        }
/*@ Assert rows == rows@pre && cols == cols@pre && matrix == matrix@pre && rhs == rhs@pre && solution == solution@pre &&
1 <= rows && rows <= 100 && 1 <= cols && cols <= 100 && Inputs(rows,cols,mm,bb) &&
0 <= rank && rank <= rows && Finished(rows,cols,mm,bb,finalmat,finalrhs,rank,pivots) && 0 <= r && r < rows &&
OutputState(rows,cols,mm,bb,finalmat,finalrhs,ss,rank,pivots,r) &&
((pivot_col == -1 && RowZero(cols,finalmat,r,cols)) ||
(0 <= pivot_col && pivot_col < cols && RowZero(cols,finalmat,r,pivot_col) && Znth(r*cols+pivot_col,finalmat,0) == 1)) && Zlength(finalmat) == rows*cols && Binary(finalmat) && Zlength(finalrhs) == rows && Binary(finalrhs) &&
IntArray::full(matrix,rows*cols,finalmat) * IntArray::full(rhs,rows,finalrhs) * IntArray::full(solution,cols,ss) */
        if (pivot_col < 0 && (rhs[r] & 1)) return 0;
        if (pivot_col >= 0) solution[pivot_col] = rhs[r] & 1;
    }
    return 1;
}
