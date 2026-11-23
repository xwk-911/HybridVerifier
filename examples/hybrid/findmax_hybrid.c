// QCP-native findMax: linked-list scan, branch, call, and a result-field write.
// NL updates and generated obligations are evidence, not a discharged proof.
#include "../sll_def.h"

struct max_result {
  int value;
};

int readData(struct list *p)
/*@ Require p != 0 &&
      NL("p owns a readable and writable int data field. No ownership of p's next field or of any other node is required.")
    Ensure
      NL("p retains its entry pointer. Its data field is still owned, readable and writable, and unchanged. The return value equals the entry value of that data field. No other memory is modified.")
*/
{
  return p->data;
}

int findMax(struct list *p, struct max_result *out)
/*@ With (l: list Z)
    Require p != 0 &&
      sll(p, l) * undef_data_at(&(out->value), int)
    Ensure out->value == __return && sll(p@pre, l) &&
      NL("The return value is the maximum of the original nonempty sequence l: every element of l is at most the return value, and some element of l equals the return value.")
*/
{
  /*@ p != 0 && sll(p, l)
      which implies
      exists xs, l == cons(p->data, xs) && sll(p->next, xs)
  */
  int m = p->data;
  p = p->next;
  /*@ Inv
      NL("The original nonempty sequence l is the concatenation of a nonempty processed prefix and a remaining suffix rooted at the current pointer p. m is the maximum of that processed prefix, including attainment by a prefix element. The original list rooted at p@pre is acyclic and unchanged; the prefix and suffix together own all its data and next fields exclusively, with no overlap.") &&
      NL("out retains its entry pointer and exclusively owns a writable int value field, separate from every list node. Its value is not constrained yet. The local cells of p, out and m remain available. A call transfers only the resources described by its contract; list resources outside the data field passed to readData remain framed.")
  */
  while (p != 0) {
    int v = readData(p);
    if (v > m) {
      m = v;
    }
    p = p->next;
  }
  out->value = m;
  return m;
}
