#include <stdbool.h>

int algoveri_linearsys_gf2(int rows, int cols, int *matrix, int *rhs, int *solution)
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
