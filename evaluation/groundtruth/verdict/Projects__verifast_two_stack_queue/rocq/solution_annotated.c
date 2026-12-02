#include "sll_def.h"
struct stack {
    struct list *head;
};
/*@ Extern Coq (Stack : Z -> list Z -> Assertion) */
/*@ Import Coq Require Import PVbench.Projects.verifast_two_stack_queue.rocq.helper_lib */

struct list *alloc_node(void)
/*@ Require emp
    Ensure __return != 0 && __return->data == 0 && __return->next == 0 */;
void release_node(struct list *p)
/*@ Require exists value next, p->data == value && p->next == next && emp
    Ensure emp */;
struct stack *alloc_stack(void)
/*@ Require emp Ensure __return != 0 && __return->head == 0 */;
void release_stack(struct stack *p)
/*@ Require exists head, p->head == head && emp Ensure emp */;

/*@ Extern Coq (QueuePair : Z -> Z -> list Z -> Assertion) (EmptyFlag : list Z -> Z -> Prop) */
/*@ Import Coq Require Import PVbench.Projects.verifast_two_stack_queue.rocq.spec_lib */
static struct stack *stack_create(void)
/*@ Require emp Ensure Stack(__return, nil) */
{
    struct stack *stack = alloc_stack();
    stack->head = (void *)0;
    return stack;
}
static void stack_push(struct stack *stack, int value)
/*@ With xs Require Stack(stack, xs)
    Ensure Stack(stack, cons(value, xs)) */
{
    /*@ Assert exists head, stack == stack@pre && value == value@pre &&
            store(&(stack->head), head) * sll(head, xs) */
    struct list *node = alloc_node();
    node->next = stack->head;
    node->data = value;
    stack->head = node;
}
static int stack_pop(struct stack *stack)
/*@ With value xs Require Stack(stack, cons(value, xs))
    Ensure __return == value && Stack(stack, xs) */
{
    /*@ Assert exists head next, stack == stack@pre && head != 0 &&
            store(&(stack->head), head) *
            store(&(head->data), value) * store(&(head->next), next) *
            sll(next, xs) */
    struct list *head = stack->head;
    int value = head->data;
    stack->head = head->next;
    release_node(head);
    return value;
}
static void stack_dispose(struct stack *stack)
/*@ With xs Require Stack(stack, xs) Ensure emp */
{
    /*@ Assert exists head, stack == stack@pre &&
            store(&(stack->head), head) * sll(head, xs) */
    struct list *head = stack->head;
    struct list *cur = head;
    /*@ Inv exists rest, stack == stack@pre &&
            store(&(stack->head), head) * sll(cur, rest) */
    while (cur != (void *)0) {
        /*@ Assert exists rest next value, stack == stack@pre && cur != 0 &&
                store(&(stack->head), head) * store(&(cur->data), value) *
                store(&(cur->next), next) * sll(next, rest) */
        struct list *next = cur->next;
        release_node(cur);
        cur = next;
    }
    release_stack(stack);
}
static int stack_empty(struct stack *stack)
/*@ With xs Require Stack(stack,xs) Ensure EmptyFlag(xs,__return) && Stack(stack,xs) */
{
    /*@ Assert exists head, stack == stack@pre && store(&(stack->head),head) * sll(head,xs) */
    return stack->head == 0;
}
static void stack_reverse_transfer(struct stack *source, struct stack *destination)
/*@ With xs ys Require Stack(source,xs) * Stack(destination,ys)
 Ensure Stack(source,nil) * Stack(destination,app(rev(xs),ys)) */
{
    /*@ Assert source == source@pre && destination == destination@pre && xs == app(nil,xs) &&
        Stack(source,xs) * Stack(destination,app(rev(nil),ys)) */
    /*@ Inv exists done todo, source == source@pre && destination == destination@pre && xs == app(done,todo) &&
        Stack(source,todo) * Stack(destination,app(rev(done),ys)) */
    while (!stack_empty(source)) {
        /*@ Assert exists done value rest, source == source@pre && destination == destination@pre &&
            xs == app(done,cons(value,rest)) && Stack(source,cons(value,rest)) * Stack(destination,app(rev(done),ys)) */
        int value = stack_pop(source);
        stack_push(destination, value);
    }
}
static void stack_fill(struct stack *back, int *values, int n)
/*@ With xs Require 0 <= n && n <= 10000 && Zlength(xs) == n &&
    Stack(back,nil) * IntArray::full(values,n,xs)
 Ensure Stack(back,rev(xs)) * IntArray::full(values,n,xs) */
{
    int i = 0;
    /*@ Assert back == back@pre && values == values@pre && n == n@pre && i == 0 &&
        0 <= n && n <= 10000 && Zlength(xs) == n &&
        Stack(back,rev(sublist(0,i,xs))) * IntArray::full(values,n,xs) */
    /*@ Inv back == back@pre && values == values@pre && n == n@pre &&
        0 <= n && n <= 10000 && Zlength(xs) == n && 0 <= i && i <= n &&
        Stack(back,rev(sublist(0,i,xs))) * IntArray::full(values,n,xs) */
    while (i < n) {
        stack_push(back, values[i]);
        i++;
    }
}
static int queue_take(struct stack *front, struct stack *back)
/*@ With value rest Require QueuePair(front,back,cons(value,rest))
 Ensure __return == value && QueuePair(front,back,rest) */
{
    /*@ Assert exists fronts backs, front == front@pre && back == back@pre &&
        cons(value,rest) == app(fronts,rev(backs)) && Stack(front,fronts) * Stack(back,backs) */
    if (stack_empty(front)) {
        stack_reverse_transfer(back, front);
    }
    /*@ Assert exists fronts backs, front == front@pre && back == back@pre &&
        rest == app(fronts,rev(backs)) && Stack(front,cons(value,fronts)) * Stack(back,backs) */
    return stack_pop(front);
}
static int queue_drain(struct stack *front, struct stack *back, int *out, int n)
/*@ With xs old Require 0 <= n && n <= 10000 && Zlength(xs) == n && Zlength(old) == n &&
    QueuePair(front,back,xs) * IntArray::full(out,n,old)
 Ensure __return == n && QueuePair(front,back,nil) * IntArray::full(out,n,xs) */
{
    int i = 0;
    /*@ Assert front == front@pre && back == back@pre && out == out@pre && n == n@pre && i == 0 &&
        0 <= n && n <= 10000 && Zlength(xs) == n && Zlength(old) == n && xs == app(nil,xs) &&
        QueuePair(front,back,xs) * IntArray::full(out,n,app(nil,sublist(i,n,old))) */
    /*@ Inv exists done todo, front == front@pre && back == back@pre && out == out@pre && n == n@pre &&
        0 <= n && n <= 10000 && Zlength(xs) == n && Zlength(old) == n &&
        xs == app(done,todo) && Zlength(done) == i && 0 <= i && i <= n &&
        QueuePair(front,back,todo) * IntArray::full(out,n,app(done,sublist(i,n,old))) */
    while (i < n) {
        /*@ Assert exists done value rest, front == front@pre && back == back@pre && out == out@pre && n == n@pre &&
            0 <= n && n <= 10000 && Zlength(xs) == n && Zlength(old) == n &&
            xs == app(done,cons(value,rest)) && Zlength(done) == i && 0 <= i && i < n &&
            QueuePair(front,back,cons(value,rest)) * IntArray::full(out,n,app(done,sublist(i,n,old))) */
        out[i] = queue_take(front, back);
        i++;
    }
    return i;
}
int two_stack_queue_client(int *values, int n, int *out)
/*@ With xs old Require 0 <= n && n <= 10000 && Zlength(xs) == n && Zlength(old) == n &&
    IntArray::full(values,n,xs) * IntArray::full(out,n,old)
 Ensure __return == n && IntArray::full(values,n,xs) * IntArray::full(out,n,xs) */
{
    struct stack *front = stack_create();
    struct stack *back = stack_create();
    stack_fill(back, values, n);
    /*@ Assert values == values@pre && n == n@pre && out == out@pre &&
        0 <= n && n <= 10000 && Zlength(xs) == n && Zlength(old) == n &&
        QueuePair(front,back,xs) * IntArray::full(values,n,xs) * IntArray::full(out,n,old) */
    int count = queue_drain(front, back, out, n);
    /*@ Assert values == values@pre && n == n@pre && out == out@pre && count == n &&
        0 <= n && n <= 10000 && Zlength(xs) == n &&
        Stack(front,nil) * Stack(back,nil) * IntArray::full(values,n,xs) * IntArray::full(out,n,xs) */
    stack_dispose(front);
    stack_dispose(back);
    return count;
}
