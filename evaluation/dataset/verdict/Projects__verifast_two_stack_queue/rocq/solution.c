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

{
    struct stack *stack = alloc_stack();
    stack->head = (void *)0;
    return stack;
}
static void stack_push(struct stack *stack, int value)

{
    
    struct list *node = alloc_node();
    node->next = stack->head;
    node->data = value;
    stack->head = node;
}
static int stack_pop(struct stack *stack)

{
    
    struct list *head = stack->head;
    int value = head->data;
    stack->head = head->next;
    release_node(head);
    return value;
}
static void stack_dispose(struct stack *stack)

{
    
    struct list *head = stack->head;
    struct list *cur = head;
    
    while (cur != (void *)0) {
        
        struct list *next = cur->next;
        release_node(cur);
        cur = next;
    }
    release_stack(stack);
}
static int stack_empty(struct stack *stack)

{
    
    return stack->head == 0;
}
static void stack_reverse_transfer(struct stack *source, struct stack *destination)

{
    
    
    while (!stack_empty(source)) {
        
        int value = stack_pop(source);
        stack_push(destination, value);
    }
}
static void stack_fill(struct stack *back, int *values, int n)

{
    int i = 0;
    
    
    while (i < n) {
        stack_push(back, values[i]);
        i++;
    }
}
static int queue_take(struct stack *front, struct stack *back)

{
    
    if (stack_empty(front)) {
        stack_reverse_transfer(back, front);
    }
    
    return stack_pop(front);
}
static int queue_drain(struct stack *front, struct stack *back, int *out, int n)

{
    int i = 0;
    
    
    while (i < n) {
        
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
    
    int count = queue_drain(front, back, out, n);
    
    stack_dispose(front);
    stack_dispose(back);
    return count;
}
