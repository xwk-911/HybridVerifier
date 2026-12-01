# Singly Linked List Operations

## Description

Implement three basic operations on null-terminated singly linked lists of integers.

## Input

A list is given by a pointer to its first node, or `NULL` when empty:

```c
struct list {
   int data;
   struct list *next;
};
```

- `length` receives a list `p` with at most $2^{31} - 1$ nodes.
- `reverse` receives a list `p`.
- `append` receives two disjoint lists `x` and `y`.

## Output

- `length` returns the number of nodes of `p` and leaves the list unchanged.
- `reverse` reverses `p` in place and returns the new head.
- `append` links `y` after the last node of `x` and returns the head of the concatenation.
