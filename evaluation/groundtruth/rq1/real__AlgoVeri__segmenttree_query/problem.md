Task: Range-Max Segment Tree Query

Given a range-max segment tree and a query interval, return the maximum value stored at any index inside the query interval.

The intended algorithm recursively visits only the tree nodes needed for the query: return a node value for full overlap, ignore disjoint ranges, and combine partial overlaps by taking the maximum.

The C implementation stores tree nodes in a caller-owned node array and uses integer child indices instead of heap pointers. This is still a real range-max segment tree; the array pool only makes node ownership explicit for QCP verification.
