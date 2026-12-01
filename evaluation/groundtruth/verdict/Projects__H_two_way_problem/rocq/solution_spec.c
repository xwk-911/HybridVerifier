/* QCP-ready musl Two-Way challenge source. No solution annotations.
 * The executable function uses the supplied QCP-compatible representation:
 * 32-bit size_t, expanded macros, and parser-compatible C expressions.
 */
typedef unsigned int size_t;

/*@ Import Coq Require Import PVbench.Projects.H_two_way_problem.rocq.spec_lib */
/*@ Import Lean import strstr_rel_lib */
/*@ Import Lean open scoped SimpleC */
/*@ Extern Coq (UCharArray::full : Z -> Z -> list Z -> Assertion)
                (Zlength : {A} -> list A -> Z)
                (app : {A} -> list A -> list A -> list A)
                (cons : {A} -> A -> list A -> list A)
                (nil : {A} -> list A)
                (sublist : {A} -> Z -> Z -> list A -> list A)
                (nonzero_bytes : list Z -> Prop)
                (strstr_result : list Z -> list Z -> Z -> Z -> Prop) */

int memcmp(const void *a, const void *b, size_t count)
/*@ compare_cases
    With (bytes : list Z)
		Require exists off,
				b == pointer_offset(a, off, unsigned char) &&
				0 <= off && off+count <= Zlength(bytes)+1 &&
				UCharArray::full(a, Zlength(bytes)+1,
					app(bytes, cons(0, nil)))
    Ensure
      (exists off,
          __return == 0 && b@pre == pointer_offset(a@pre, off, unsigned char) &&
          0 <= off && off + count <= Zlength(bytes) + 1 &&
          sublist(0, count, app(bytes, cons(0, nil))) ==
            sublist(off, off + count, app(bytes, cons(0, nil))) &&
          UCharArray::full(a@pre, Zlength(bytes) + 1, app(bytes, cons(0, nil)))) ||
      (exists off,
          __return != 0 && b@pre == pointer_offset(a@pre, off, unsigned char) &&
          0 <= off && off + count <= Zlength(bytes) + 1 &&
          sublist(0, count, app(bytes, cons(0, nil))) !=
            sublist(off, off + count, app(bytes, cons(0, nil))) &&
          UCharArray::full(a@pre, Zlength(bytes) + 1, app(bytes, cons(0, nil))))
	*/
;

void *memchr(const void *s, int c, size_t count)
/*@ search_cases
    With (suffix : list Z)
		Require c == 0 && nonzero_bytes(suffix) &&
				UCharArray::full(s, Zlength(suffix)+1,
					app(suffix, cons(0, nil)))
    Ensure
      (__return == 0 && count <= Zlength(suffix) &&
       UCharArray::full(s@pre, Zlength(suffix) + 1, app(suffix, cons(0, nil)))) ||
      (__return != 0 && Zlength(suffix) < count &&
       __return == pointer_offset(s@pre, Zlength(suffix), unsigned char) &&
       UCharArray::full(s@pre, Zlength(suffix) + 1, app(suffix, cons(0, nil))))
    */
;

static char *twoway_strstr(/* contest_watermark */ const unsigned char *h, const unsigned char *n)
/*@ With (hs ns : list Z)
	Require nonzero_bytes(hs) && nonzero_bytes(ns) &&
			5 <= Zlength(ns) && 4 <= Zlength(hs) &&
			Zlength(ns) <= 4294967295 &&
			Zlength(hs) <= 4294967295 &&
			UCharArray::full(h, Zlength(hs)+1, app(hs, cons(0, nil))) *
			UCharArray::full(n, Zlength(ns)+1, app(ns, cons(0, nil)))
	Ensure strstr_result(hs, ns, h@pre, __return) &&
		   UCharArray::full(h@pre, Zlength(hs)+1, app(hs, cons(0, nil))) *
		   UCharArray::full(n, Zlength(ns)+1, app(ns, cons(0, nil)))
*/
{
	const unsigned char *z;
	size_t l, ip, jp, k, p, ms, p0, mem, mem0;

	size_t byteset[32 / 4] = {0};

	size_t shift[256] = {0};

	
	/* Computing length of needle and fill shift table */
	for (l = 0; n[l] && h[l]; l++)
	{
		byteset[(size_t)n[l] / (8 * 4)] =
			byteset[(size_t)n[l] / (8 * 4)] |
			((size_t)1 << ((size_t)n[l] % (8 * 4)));
		shift[n[l]] = l + 1;
	}
	if (n[l])
		return 0; 

	/* Compute maximal suffix */
	ip = -1;
	jp = 0;
	p = 1;
	k = 1;

	while (jp + k < l)
	{
		if (n[ip + k] == n[jp + k])
		{
			if (k == p)
			{
				jp += p;
				k = 1;
			}
			else
				k++;
		}
		else if (n[ip + k] > n[jp + k])
		{
			jp += k;
			k = 1;
			p = jp - ip;
		}
		else
		{
			ip = jp;
			jp++;
			p = 1;
			k = 1;
		}
	}
	ms = ip;
	p0 = p;

	/* And with the opposite comparison */
	ip = -1;
	jp = 0;
	p = 1;
	k = 1;

	while (jp + k < l)
	{
		if (n[ip + k] == n[jp + k])
		{
			if (k == p)
			{
				jp += p;
				k = 1;
			}
			else
				k++;
		}
		else if (n[ip + k] < n[jp + k])
		{
			jp += k;
			k = 1;
			p = jp - ip;
		}
		else
		{
			ip = jp;
			jp++;
			p = 1;
			k = 1;
		}
	}
	mem0 = ms;
	mem = p;
	if (ip + 1 > ms + 1)
		ms = ip;
	else
		p = p0;

	/* Periodic needle? */
	if (memcmp(n, n + p, ms + 1))
	{
		mem0 = 0;
		p = ((ms) > ( l - ms - 1) ? (ms) : ( l - ms - 1)) + 1;
	}
	else
		mem0 = l - p;
	mem = 0;

	/* Initialize incremental end-of-haystack pointer */
	z = h;

	
	/* Search loop */
	for (;;)
	{

		/* Update incremental end-of-haystack pointer */
		if (z - h < l)
		{

			size_t grow = l | 63;
			const unsigned char *z2 = memchr(z, 0, grow);
			if (z2)
			{
				z = z2;
				if (z - h < l)
					return 0;
			}
			else
				z += grow;
		}

		
		/* Check last byte first; advance by shift on mismatch */
		if (((byteset)[(size_t)( h[l - 1]) / (8 * 4)]  &(size_t) 1 << ((size_t)( h[l - 1]) % (8 * 4))))
		{
			k = l - shift[h[l - 1]];
			if (k)
			{
				if (k < mem)
					k = mem;
				h += k;
				mem = 0;
				continue;
			}
		}
		else
		{
			h += l;
			mem = 0;
			continue;
		}

		
		/* Compare right half */
		for (k = ((ms + 1) > ( mem) ? (ms + 1) : ( mem)); n[k] && n[k] == h[k]; k++)
			;
		if (n[k])
		{
			h += k - ms;
			mem = 0;
			continue;
		}

		/* Compare left half */
		for (k = ms + 1; k > mem && n[k - 1] == h[k - 1]; k--)
			;
		if (k <= mem)
			return (char *)h;
		h += p;
		mem = mem0;
	}
}
