
int f(int *p, int x, int y)
/*@ Require y == 1 &&
      x == y &&
      data_at(p, int, 0)
    Ensure __return == 0 &&
      data_at(p, int, 2)
*/
{
  /*@ Assert x == 1 &&
      data_at(p, int, 0) */
  *p = x + 1;
  return 0;
}
