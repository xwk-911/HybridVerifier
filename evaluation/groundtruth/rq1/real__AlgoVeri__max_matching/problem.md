Task: Maximum Bipartite Matching

Given a bipartite graph with independently sized left and right vertex sets, find a matching with as many pairs as possible. A matching may use each vertex at most once.

The intended algorithm repeatedly searches for augmenting paths and flips matched and unmatched edges along such a path. The result must be a valid matching and must be maximum: no larger matching exists.

The C entry point receives `left_size` and `right_size` separately, followed by edges whose first endpoint indexes the left set and whose second endpoint indexes the right set.
