Task: Edmonds-Karp Maximum Flow

Given a directed graph with nonnegative edge capacities, a source node, and a sink node, compute the value of a maximum flow from the source to the sink.

The intended algorithm is Edmonds-Karp: repeatedly find a shortest augmenting path in the residual graph with breadth-first search, augment by the bottleneck capacity, and update residual capacities. The result must satisfy capacity constraints, flow conservation at intermediate nodes, and maximality when no augmenting path remains.
