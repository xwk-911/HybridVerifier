// A fully formal companion to hybrid_store_pair.c.
int store_pair(int *p, int x, int y)
/*@ Require y == 1 && x == y && data_at(p, int, 0)
    Ensure __return == 0 && data_at(p@pre, int, 2)
*/
{
  *p = x + 1;
  return 0;
}
