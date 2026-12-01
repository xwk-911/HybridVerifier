#include "int_ptr_array2_def.h"
#include "graph_matrix_def.h"

int* malloc_int_array(int n)
/*@ Require 0 <= n && n < INT_MAX
    Ensure IntArray::undef_full(__return, n) */
;
/*@ Import Coq Require Import PVbench.Algorithms.prim_adjacency_matrix_return_matrix.rocq.spec_lib */
/*@ Import Coq Require Import ListLib.Base.Positional */
/*@ Extern Coq V := Z */
/*@ Extern Coq (G :: *) */
/*@ Extern Coq
  (adjacency_matrix_shape: Z -> list (list Z) -> Prop)
  (prim_const: Z -> Z -> list Z)
  (prim_blank: Z -> Z -> list (list Z))
  (prim_loop_state: Z -> G -> list (list Z) -> Z -> list Z -> list Z -> list Z -> Prop)
  (prim_scan_min: Z -> Z -> Z -> Z -> list Z -> list Z -> Prop)
  (prim_relax_state: Z -> G -> list (list Z) -> Z -> Z -> Z -> list Z -> list Z -> list Z -> Prop)
  (prim_final_parents: Z -> G -> list Z -> Prop)
  (matrix_entry: list (list Z) -> Z -> Z -> Z)
  (prim_output_half: Z -> list (list Z) -> list Z -> Z -> list (list Z) -> Prop)
  (prim_output_prefix: Z -> list (list Z) -> list Z -> Z -> list (list Z) -> Prop)
  (prim_adjacency_matrix_graph_model: Z -> G -> Z -> list (list Z) -> Prop)
  (prim_result_matrix_matches: list (list Z) -> G -> Z -> Prop)
  (prim_input_weight_bound: Z -> Z -> Prop)
  (PrimEnv: G -> Z -> Prop)
  (return_is_mst: G -> G -> Prop)
  (IntArray::undef_full: Z -> Z -> Assertion)
  (IntArray::undef_seg: Z -> Z -> Z -> Assertion)
  (IntArray::seg: Z -> Z -> Z -> list Z -> Assertion)
  (PtrArray::undef_full: Z -> Z -> Assertion)
  (PtrArray::undef_seg: Z -> Z -> Z -> Assertion)
*/

void *malloc(unsigned int size)
/*@ Require size % sizeof(void *) == 0
    Ensure PtrArray::undef_full(__return, size / sizeof(void *)) */
;

void free_int_array(int *a)
/*@ With (len: Z) (contents: list Z)
    Require IntArray::full(a, len, contents)
    Ensure emp */
;

int** prim_adjacency_matrix_return_matrix(int n, int** graph)
/*@ With (matrix: list (list Z)) (g: G) (src: V)
	    Require
	        src == 0 &&
	        2 <= n && n < INT_MAX &&
	        n * sizeof(void *) <= UINT_MAX &&
	        prim_input_weight_bound(n, 1000000000) &&
	        PrimEnv(g, src) &&

	        GraphMatrixPtr::store_graph(n, prim_adjacency_matrix_graph_model(n, g, 1000000000), graph, matrix)
		    Ensure
		        exists rg result_matrix,
		            return_is_mst(g, rg) &&
		            prim_result_matrix_matches(result_matrix, rg, 1000000000) &&

		            GraphMatrixPtr::store_graph(n, prim_adjacency_matrix_graph_model(n, g, 1000000000), graph, matrix) *
		            IntPtrArray2::full(__return, n, result_matrix)
	*/
{
    int* visited = malloc_int_array(n);
    int i = 0;

    /*@ Inv Assert n == n@pre && graph == graph@pre && src == 0 &&
        2 <= n && n < INT_MAX && n * sizeof(void *) <= UINT_MAX &&
        prim_input_weight_bound(n, 1000000000) && PrimEnv(g, src) &&
        0 <= i && i <= n &&
        GraphMatrixPtr::store_graph(n, prim_adjacency_matrix_graph_model(n, g, 1000000000), graph, matrix) *
        IntArray::seg(visited, 0, i, prim_const(i, 0)) *
        IntArray::undef_seg(visited, i, n) */

    for (; i < n; i++) {
        visited[i] = 0;
    }

    int* lowcost = malloc_int_array(n);
    i = 0;

    /*@ Inv Assert n == n@pre && graph == graph@pre && src == 0 &&
        2 <= n && n < INT_MAX && n * sizeof(void *) <= UINT_MAX &&
        prim_input_weight_bound(n, 1000000000) && PrimEnv(g, src) &&
        0 <= i && i <= n &&
        GraphMatrixPtr::store_graph(n, prim_adjacency_matrix_graph_model(n, g, 1000000000), graph, matrix) * IntArray::full(visited, n, prim_const(n, 0)) *
        IntArray::seg(lowcost, 0, i, prim_const(i, 1000000000)) *
        IntArray::undef_seg(lowcost, i, n) */

    for (; i < n; i++) {
        lowcost[i] = 1000000000;
    }

    int* vertex_parent = malloc_int_array(n);
    i = 0;

    /*@ Inv Assert n == n@pre && graph == graph@pre && src == 0 &&
        2 <= n && n < INT_MAX && n * sizeof(void *) <= UINT_MAX &&
        prim_input_weight_bound(n, 1000000000) && PrimEnv(g, src) &&
        0 <= i && i <= n &&
        GraphMatrixPtr::store_graph(n, prim_adjacency_matrix_graph_model(n, g, 1000000000), graph, matrix) * IntArray::full(visited, n, prim_const(n, 0)) *
        IntArray::full(lowcost, n, prim_const(n, 1000000000)) *
        IntArray::seg(vertex_parent, 0, i, prim_const(i, -1)) *
        IntArray::undef_seg(vertex_parent, i, n) */

    for (; i < n; i++) {
        vertex_parent[i] = -1;
    }

    lowcost[0] = 0;
    i = 0;

    /*@ Inv Assert exists seen costs parents,
        n == n@pre && graph == graph@pre && src == 0 &&
        2 <= n && n < INT_MAX && n * sizeof(void *) <= UINT_MAX &&
        prim_input_weight_bound(n, 1000000000) && PrimEnv(g, src) && 0 <= i && i <= n &&
        prim_loop_state(n, g, matrix, i, seen, costs, parents) &&
        GraphMatrixPtr::store_graph(n, prim_adjacency_matrix_graph_model(n, g, 1000000000), graph, matrix) * IntArray::full(visited, n, seen) * IntArray::full(lowcost, n, costs) *
        IntArray::full(vertex_parent, n, parents) */

    for (; i < n; i++) {
        int minIndex = -1;
        int min = 1000000000;
        int j = 0;

        /*@ Inv Assert exists seen costs parents,
        n == n@pre && graph == graph@pre && src == 0 &&
        2 <= n && n < INT_MAX && n * sizeof(void *) <= UINT_MAX &&
        prim_input_weight_bound(n, 1000000000) && PrimEnv(g, src) && 0 <= i && i < n && 0 <= j && j <= n &&
        prim_loop_state(n, g, matrix, i, seen, costs, parents) &&
        prim_scan_min(n, j, minIndex, min, seen, costs) &&
        GraphMatrixPtr::store_graph(n, prim_adjacency_matrix_graph_model(n, g, 1000000000), graph, matrix) * IntArray::full(visited, n, seen) * IntArray::full(lowcost, n, costs) *
        IntArray::full(vertex_parent, n, parents) */

        for (; j < n; j++) {
            if (visited[j] == 0 && lowcost[j] < min)  {
                min = lowcost[j];
                minIndex = j;
            }
        }

        if (0 <= minIndex && minIndex < n) {
            visited[minIndex] = 1;

            int* selected_row = graph[minIndex];
            j = 0;

            /*@ Inv Assert exists seen costs parents,
        n == n@pre && graph == graph@pre && src == 0 &&
        2 <= n && n < INT_MAX && n * sizeof(void *) <= UINT_MAX &&
        prim_input_weight_bound(n, 1000000000) && PrimEnv(g, src) && 0 <= i && i < n && 0 <= j && j <= n &&
        0 <= minIndex && minIndex < n && 0 <= min && min < 1000000000 &&
        Zlength(Znth(minIndex, matrix, nil)) == n &&
        prim_relax_state(n, g, matrix, i, minIndex, j, seen, costs, parents) &&
        prim_adjacency_matrix_graph_model(n, g, 1000000000, matrix) &&
        data_at(graph + minIndex, int *, selected_row) *
        IntPtrArray2::missing_i(graph, n, minIndex, selected_row, matrix) *
        IntArray::full(selected_row, n, Znth(minIndex, matrix, nil)) *
        IntArray::full(visited, n, seen) * IntArray::full(lowcost, n, costs) *
        IntArray::full(vertex_parent, n, parents) */

            for (; j < n; j++) {

                int w = selected_row[j];
                if (w != 1000000000) {

                    if (visited[j] == 0) {
                        if (w < lowcost[j]) {
                            lowcost[j] = w;
                            vertex_parent[j] = minIndex;
                        }
                    }
                }
            }

        }

	    }
    int** mst = (int**)malloc(sizeof(void*) * n)
      ;
    i = 0;

    /*@ Inv Assert exists seen costs parents,
        n == n@pre && graph == graph@pre && src == 0 &&
        2 <= n && n < INT_MAX && n * sizeof(void *) <= UINT_MAX &&
        prim_input_weight_bound(n, 1000000000) && PrimEnv(g, src) && prim_final_parents(n, g, parents) && 0 <= i && i <= n &&
        GraphMatrixPtr::store_graph(n, prim_adjacency_matrix_graph_model(n, g, 1000000000), graph, matrix) * IntArray::full(visited, n, seen) * IntArray::full(lowcost, n, costs) *
        IntArray::full(vertex_parent, n, parents) *
        IntPtrArray2::full(mst, i, prim_blank(i, n)) * PtrArray::undef_seg(mst, i, n) */

    for (; i < n; i++) {
        /*@ PtrArray::undef_seg(mst, i, n)
            which implies
            undef_data_at(mst + i, int *) * PtrArray::undef_seg(mst, i + 1, n) */
        mst[i] = malloc_int_array(n);
        int j = 0;

        /*@ Inv Assert exists seen costs parents row,
        n == n@pre && graph == graph@pre && src == 0 &&
        2 <= n && n < INT_MAX && n * sizeof(void *) <= UINT_MAX &&
        prim_input_weight_bound(n, 1000000000) && PrimEnv(g, src) && prim_final_parents(n, g, parents) && 0 <= i && i < n && 0 <= j && j <= n &&
        GraphMatrixPtr::store_graph(n, prim_adjacency_matrix_graph_model(n, g, 1000000000), graph, matrix) * IntArray::full(visited, n, seen) * IntArray::full(lowcost, n, costs) *
        IntArray::full(vertex_parent, n, parents) *
        IntPtrArray2::full(mst, i, prim_blank(i, n)) *
        data_at(mst + i, int *, row) *
        PtrArray::undef_seg(mst, i + 1, n) *
        IntArray::seg(row, 0, j, prim_const(j, 1000000000)) * IntArray::undef_seg(row, j, n) */

        for (; j < n; j++) {
            mst[i][j] = 1000000000;
        }

    }

    i = 0;

    /*@ Inv Assert exists seen costs parents result,
        n == n@pre && graph == graph@pre && src == 0 &&
        2 <= n && n < INT_MAX && n * sizeof(void *) <= UINT_MAX &&
        prim_input_weight_bound(n, 1000000000) && PrimEnv(g, src) && prim_final_parents(n, g, parents) && 0 <= i && i <= n &&
        adjacency_matrix_shape(n, result) &&
        prim_output_prefix(n, matrix, parents, i, result) &&
        GraphMatrixPtr::store_graph(n, prim_adjacency_matrix_graph_model(n, g, 1000000000), graph, matrix) * IntArray::full(visited, n, seen) * IntArray::full(lowcost, n, costs) *
        IntArray::full(vertex_parent, n, parents) * IntPtrArray2::full(mst, n, result) */

    for (; i < n; i++) {
        int p = vertex_parent[i];
        if (0 <= p && p < n) {

            /*@ 0 <= p && p < n &&
                GraphMatrixPtr::store_graph(n, prim_adjacency_matrix_graph_model(n, g, 1000000000), graph, matrix)
                which implies exists row,
                prim_adjacency_matrix_graph_model(n, g, 1000000000, matrix) &&
                Zlength(Znth(p, matrix, nil)) == n &&
                data_at(graph + p, int *, row) *
                IntPtrArray2::missing_i(graph, n, p, row, matrix) *
                IntArray::seg(row, 0, n, Znth(p, matrix, nil)) */
            int w = graph[p][i];

            /*@ Assert exists seen costs parents result row,
                n == n@pre && graph == graph@pre && src == 0 &&
                2 <= n && n < INT_MAX && n * sizeof(void *) <= UINT_MAX &&
                prim_input_weight_bound(n, 1000000000) && PrimEnv(g, src) &&
                0 <= i && i < n && 0 <= p && p < n &&
                prim_final_parents(n, g, parents) && p == Znth(i, parents, -1) &&
                w == matrix_entry(matrix, p, i) && adjacency_matrix_shape(n, result) &&
                prim_output_prefix(n, matrix, parents, i, result) &&
                Zlength(Znth(p, result, nil)) == n &&
                GraphMatrixPtr::store_graph(n, prim_adjacency_matrix_graph_model(n, g, 1000000000), graph, matrix) *
                IntArray::full(visited, n, seen) * IntArray::full(lowcost, n, costs) *
                IntArray::full(vertex_parent, n, parents) *
                data_at(mst + p, int *, row) *
                IntPtrArray2::missing_i(mst, n, p, row, result) *
                IntArray::seg(row, 0, n, Znth(p, result, nil)) */
            mst[p][i] = w;
            /*@ Assert exists seen costs parents result row,
                n == n@pre && graph == graph@pre && src == 0 &&
                2 <= n && n < INT_MAX && n * sizeof(void *) <= UINT_MAX &&
                prim_input_weight_bound(n, 1000000000) && PrimEnv(g, src) &&
                0 <= i && i < n && 0 <= p && p < n &&
                prim_final_parents(n, g, parents) && p == Znth(i, parents, -1) &&
                w == matrix_entry(matrix, p, i) && adjacency_matrix_shape(n, result) &&
                prim_output_half(n, matrix, parents, i, result) &&
                Zlength(Znth(i, result, nil)) == n &&
                GraphMatrixPtr::store_graph(n, prim_adjacency_matrix_graph_model(n, g, 1000000000), graph, matrix) *
                IntArray::full(visited, n, seen) * IntArray::full(lowcost, n, costs) *
                IntArray::full(vertex_parent, n, parents) *
                data_at(mst + i, int *, row) *
                IntPtrArray2::missing_i(mst, n, i, row, result) *
                IntArray::seg(row, 0, n, Znth(i, result, nil)) */
            mst[i][p] = w;

        }
    }

    free_int_array(visited) ;
    free_int_array(lowcost) ;
    free_int_array(vertex_parent) ;
    return mst;
}
