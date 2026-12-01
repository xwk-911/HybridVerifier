Task: Bipartite Graph Check

Given an undirected graph, decide whether its vertices can be colored with two colors so that every edge connects vertices of different colors. If such a coloring exists, return one valid coloring; otherwise report that the graph is not bipartite.

The intended algorithm explores each connected component, assigning alternating colors along edges and rejecting exactly when an edge forces two adjacent vertices to have the same color.

The C function receives caller-owned scratch arrays for the queue and adjacency matrix; these arrays are temporary workspace and do not change the required two-coloring semantics.
