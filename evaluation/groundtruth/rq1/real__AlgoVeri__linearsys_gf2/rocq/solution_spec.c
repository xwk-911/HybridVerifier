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
    for (int col = 0; col < cols && rank < rows; col++) {
        int pivot = -1;
        for (int r = rank; r < rows; r++) {
            if (matrix[r * cols + col] & 1) {
                pivot = r;
                break;
            }
        }
        if (pivot < 0) continue;
        for (int c = 0; c < cols; c++) {
            int tmp = matrix[rank * cols + c];
            matrix[rank * cols + c] = matrix[pivot * cols + c];
            matrix[pivot * cols + c] = tmp;
        }
        int tmp_rhs = rhs[rank];
        rhs[rank] = rhs[pivot];
        rhs[pivot] = tmp_rhs;
        for (int r = 0; r < rows; r++) {
            if (r != rank && (matrix[r * cols + col] & 1)) {
            for (int c = col; c < cols; c++) {
                matrix[r * cols + c] ^= matrix[rank * cols + c];
            }
            rhs[r] ^= rhs[rank];
            }
        }
        rank++;
    }
    for (int i = 0; i < cols; i++) solution[i] = 0;
    for (int r = 0; r < rows; r++) {
        int pivot_col = -1;
        for (int c = 0; c < cols; c++) {
            if (matrix[r * cols + c] & 1) {
                pivot_col = c;
                break;
            }
        }
        if (pivot_col < 0 && (rhs[r] & 1)) return 0;
        if (pivot_col >= 0) solution[pivot_col] = rhs[r] & 1;
    }
    return 1;
}
