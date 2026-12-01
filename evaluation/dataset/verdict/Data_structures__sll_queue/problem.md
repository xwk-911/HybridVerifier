# Queue on a Singly Linked List

## Description

Maintain a first-in first-out queue of integers stored in a singly linked list with head and tail pointers, supporting creation, insertion at the back and removal from the front.

## Input

List nodes have this type:

```c
struct list {
   int data;
   struct list *next;
};
```

- `init_empty_queue` takes no arguments.
- `enqueue` receives a queue `q` and an integer `x`.
- `dequeue` receives a non-empty queue `q`.

## Output

- `init_empty_queue` returns a new empty queue.
- `enqueue` appends `x` at the back of `q`.
- `dequeue` removes the element at the front of `q` and returns it.
