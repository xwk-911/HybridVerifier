# Merge Sort on a Singly Linked List

## Description

Sort a null-terminated singly linked list of integers into nondecreasing order using top-down merge sort, relinking the existing nodes.

## Input

A list is given by a pointer to its first node, or `NULL` when empty:

```c
struct list {
   int data;
   struct list *next;
};
```

The function receives the head `x` of the list.

## Output

Return the head of a list holding the same values in nondecreasing order.
