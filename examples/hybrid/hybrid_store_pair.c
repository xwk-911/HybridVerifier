
int f(int *p, int x, int y)
/*@ Require emp &&
      y == 1 &&
      NL("At entry, x equals y.") &&
      NL("p owns one readable and writable int cell containing zero.")
    Ensure emp &&
      NL("The function returns zero.") &&
      NL("At exit, p still owns the same readable and writable int cell, now containing two.")
*/
{
  /*@ Assert emp &&
      NL("At this point, x equals one.") &&
      NL("p still owns the same readable and writable int cell containing zero.") */
  *p = x + 1;
  return 0;
}
