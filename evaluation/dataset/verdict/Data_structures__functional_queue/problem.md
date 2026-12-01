# Queue from Two Stacks

## Description

Maintain a first-in first-out queue of integers represented by two singly linked stacks, a front stack and a back stack, supporting insertion at the back and removal from the front.

## Input

List nodes have this type:

```c
struct list {
   int data;
   struct list *next;
};
```

In a queue, `l1` is the front stack and `l2` the back stack.

- `enqueue` receives a queue `q` and an integer `x`.
- `dequeue` receives a non-empty queue `q`.

## Output

- `enqueue` appends `x` at the back of `q`.
- `dequeue` removes the element at the front of `q` and returns it.
