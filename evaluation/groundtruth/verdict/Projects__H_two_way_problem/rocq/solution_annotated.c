/* QCP-ready musl Two-Way challenge source. No solution annotations.
 * The executable function uses the supplied QCP-compatible representation:
 * 32-bit size_t, expanded macros, and parser-compatible C expressions.
 */
typedef unsigned int size_t;

/*@ Import Coq Require Import PVbench.Projects.H_two_way_problem.rocq.spec_lib */
/*@ Import Coq Require Import PVbench.Projects.H_two_way_problem.rocq.helper_lib */
/*@ Extern Coq (Idx : Z -> Z) (Cut : Z -> Z) (Grow : Z -> Z) (Max2 : Z -> Z -> Z)
 (unsigned_last_nbits : Z -> Z -> Z)
 (Memory : Z -> Z -> Prop)
 (Scan : list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
 (Suffix : list Z -> Z -> Z -> Z -> Prop) (Candidate : list Z -> Z -> Z -> Prop)
 (Plan : list Z -> Z -> Z -> Z -> Prop) (NoEarlier : list Z -> list Z -> Z -> Prop)
 (EqRange : list Z -> list Z -> Z -> Z -> Z -> Prop)
 (Prepared : list Z -> Z -> list Z -> list Z -> Prop) */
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

/*@ Inv exists bs sh, n == n@pre && nonzero_bytes(hs) && nonzero_bytes(ns) &&
 5 <= Zlength(ns) && 4 <= Zlength(hs) && Zlength(ns) <= 4294967295 && Zlength(hs) <= 4294967295 && h == h@pre && 0 <= l && l <= Zlength(ns) && l <= Zlength(hs) &&
 Zlength(bs) == 8 && Zlength(sh) == 256 && Prepared(ns,l,bs,sh) && UCharArray::full(h@pre,Zlength(hs)+1,app(hs,cons(0,nil))) *
 UCharArray::full(n,Zlength(ns)+1,app(ns,cons(0,nil))) *
 UIntArray::full(byteset,8,bs) * UIntArray::full(shift,256,sh) * has_permission(&z) * has_permission(&ip) * has_permission(&jp) * has_permission(&k) * has_permission(&p) * has_permission(&ms) * has_permission(&p0) * has_permission(&mem) * has_permission(&mem0) */
	for (l = 0; n[l] && h[l]; l++)
	{
/*@ Assert exists bs sh, n == n@pre && nonzero_bytes(hs) && nonzero_bytes(ns) &&
 5 <= Zlength(ns) && 4 <= Zlength(hs) && Zlength(ns) <= 4294967295 && Zlength(hs) <= 4294967295 && h == h@pre && 0 <= l && l < Zlength(ns) && l < Zlength(hs) &&
 0 <= Znth(l,app(ns,cons(0,nil)),0) && Znth(l,app(ns,cons(0,nil)),0) < 256 && 0 <= Znth(l,app(ns,cons(0,nil)),0)/32 && Znth(l,app(ns,cons(0,nil)),0)/32 < 8 &&
 Zlength(bs) == 8 && Zlength(sh) == 256 && Prepared(ns,l,bs,sh) && UCharArray::full(h@pre,Zlength(hs)+1,app(hs,cons(0,nil))) *
 UCharArray::full(n,Zlength(ns)+1,app(ns,cons(0,nil))) *
 UIntArray::full(byteset,8,bs) * UIntArray::full(shift,256,sh) * has_permission(&z) * has_permission(&ip) * has_permission(&jp) * has_permission(&k) * has_permission(&p) * has_permission(&ms) * has_permission(&p0) * has_permission(&mem) * has_permission(&mem0) */
		byteset[(size_t)n[l] / (8 * 4)] =
			byteset[(size_t)n[l] / (8 * 4)] |
			((size_t)1 << ((size_t)n[l] % (8 * 4)));
		shift[n[l]] = l + 1;
	}
	if (n[l])
		return 0; 


/*@ Assert exists bs sh, n == n@pre && nonzero_bytes(hs) && nonzero_bytes(ns) &&
 5 <= Zlength(ns) && 4 <= Zlength(hs) && Zlength(ns) <= 4294967295 && Zlength(hs) <= 4294967295 && h == h@pre && l == Zlength(ns) && 5 <= l && l <= Zlength(hs) &&
 Prepared(ns,l,bs,sh) && UCharArray::full(h@pre,Zlength(hs)+1,app(hs,cons(0,nil))) *
 UCharArray::full(n,Zlength(ns)+1,app(ns,cons(0,nil))) *
 UIntArray::full(byteset,8,bs) * UIntArray::full(shift,256,sh) * has_permission(&z) * has_permission(&ip) * has_permission(&jp) * has_permission(&k) * has_permission(&p) * has_permission(&ms) * has_permission(&p0) * has_permission(&mem) * has_permission(&mem0) */
	/* Compute maximal suffix */
	ip = -1;
	jp = 0;
	p = 1;
	k = 1;


/*@ Inv exists bs sh, n == n@pre && nonzero_bytes(hs) && nonzero_bytes(ns) &&
 5 <= Zlength(ns) && 4 <= Zlength(hs) && Zlength(ns) <= 4294967295 && Zlength(hs) <= 4294967295 && h == h@pre && l == Zlength(ns) && l <= Zlength(hs) &&
 0 <= ip && ip <= 4294967295 && -1 <= Idx(ip) && Idx(ip) < jp && 0 <= jp &&
 1 <= k && k <= p && jp+k <= l && p <= l &&
 unsigned_last_nbits(ip+k,32) == Idx(ip)+k && 0 <= Idx(ip)+k && Idx(ip)+k < l &&
 unsigned_last_nbits(jp+k,32) == jp+k && 
 Prepared(ns,l,bs,sh) && Scan(ns,1,l,ip,jp,k,p) && UCharArray::full(h@pre,Zlength(hs)+1,app(hs,cons(0,nil))) *
 UCharArray::full(n,Zlength(ns)+1,app(ns,cons(0,nil))) *
 UIntArray::full(byteset,8,bs) * UIntArray::full(shift,256,sh) * has_permission(&z) * has_permission(&ms) * has_permission(&p0) * has_permission(&mem) * has_permission(&mem0) */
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
/*@ Assert exists bs sh, n == n@pre && nonzero_bytes(hs) && nonzero_bytes(ns) &&
 5 <= Zlength(ns) && 4 <= Zlength(hs) && Zlength(ns) <= 4294967295 && Zlength(hs) <= 4294967295 && h == h@pre && l == Zlength(ns) && l <= Zlength(hs) &&
 Prepared(ns,l,bs,sh) && Suffix(ns,1,ip,p) && UCharArray::full(h@pre,Zlength(hs)+1,app(hs,cons(0,nil))) *
 UCharArray::full(n,Zlength(ns)+1,app(ns,cons(0,nil))) *
 UIntArray::full(byteset,8,bs) * UIntArray::full(shift,256,sh) * has_permission(&z) * has_permission(&jp) * has_permission(&k) * has_permission(&ms) * has_permission(&p0) * has_permission(&mem) * has_permission(&mem0) */
	ms = ip;
	p0 = p;

	/* And with the opposite comparison */
	ip = -1;
	jp = 0;
	p = 1;
	k = 1;


/*@ Inv exists bs sh, n == n@pre && nonzero_bytes(hs) && nonzero_bytes(ns) &&
 5 <= Zlength(ns) && 4 <= Zlength(hs) && Zlength(ns) <= 4294967295 && Zlength(hs) <= 4294967295 && h == h@pre && l == Zlength(ns) && l <= Zlength(hs) &&
 0 <= ip && ip <= 4294967295 && -1 <= Idx(ip) && Idx(ip) < jp && 0 <= jp &&
 1 <= k && k <= p && jp+k <= l && p <= l &&
 unsigned_last_nbits(ip+k,32) == Idx(ip)+k && 0 <= Idx(ip)+k && Idx(ip)+k < l &&
 unsigned_last_nbits(jp+k,32) == jp+k && 
 Prepared(ns,l,bs,sh) && Suffix(ns,1,ms,p0) && Scan(ns,-1,l,ip,jp,k,p) && UCharArray::full(h@pre,Zlength(hs)+1,app(hs,cons(0,nil))) *
 UCharArray::full(n,Zlength(ns)+1,app(ns,cons(0,nil))) *
 UIntArray::full(byteset,8,bs) * UIntArray::full(shift,256,sh) * has_permission(&z) * has_permission(&mem) * has_permission(&mem0) */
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


/*@ Assert exists bs sh, n == n@pre && nonzero_bytes(hs) && nonzero_bytes(ns) &&
 5 <= Zlength(ns) && 4 <= Zlength(hs) && Zlength(ns) <= 4294967295 && Zlength(hs) <= 4294967295 && h == h@pre && l == Zlength(ns) && l <= Zlength(hs) &&
 Prepared(ns,l,bs,sh) && Candidate(ns,ms,p) && 0 <= Cut(ms) && Cut(ms) < l &&
 1 <= p && p+Cut(ms) <= l && unsigned_last_nbits(ms+1,32) == Cut(ms) &&
 UCharArray::full(h@pre,Zlength(hs)+1,app(hs,cons(0,nil))) *
 UCharArray::full(n,Zlength(ns)+1,app(ns,cons(0,nil))) *
 UIntArray::full(byteset,8,bs) * UIntArray::full(shift,256,sh) * has_permission(&z) * has_permission(&ip) * has_permission(&jp) * has_permission(&k) * has_permission(&p0) * has_permission(&mem) * has_permission(&mem0) */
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

	

/*@ Assert exists bs sh off ending, n == n@pre && nonzero_bytes(hs) && nonzero_bytes(ns) &&
 5 <= Zlength(ns) && 4 <= Zlength(hs) && Zlength(ns) <= 4294967295 && Zlength(hs) <= 4294967295 && l == Zlength(ns) && 5 <= l && 0 <= off && off <= ending && ending <= Zlength(hs) &&
 h == h@pre+off && z == h@pre+ending && Plan(ns,ms,p,mem0) &&
 0 <= Cut(ms) && Cut(ms) < l && 1 <= p && p <= l && 0 <= mem0 && mem0 < l && 0 <= mem && mem <= mem0 &&
 Memory(mem,mem0) && unsigned_last_nbits(ms+1,32) == Cut(ms) &&
 NoEarlier(hs,ns,off) && EqRange(hs,ns,off,0,mem) &&
 Zlength(bs) == 8 && Zlength(sh) == 256 && Prepared(ns,l,bs,sh) && UCharArray::full(h@pre,off,sublist(0,off,hs)) *
 UCharArray::full(h,Zlength(hs)-off+1,app(sublist(off,Zlength(hs),hs),cons(0,nil))) *
 UCharArray::full(n,Zlength(ns)+1,app(ns,cons(0,nil))) *
 UIntArray::full(byteset,8,bs) * UIntArray::full(shift,256,sh) * has_permission(&ip) * has_permission(&jp) * has_permission(&k) * has_permission(&p0) */
	/* Search loop */

/*@ Inv Assert exists bs sh off ending, n == n@pre && nonzero_bytes(hs) && nonzero_bytes(ns) &&
 5 <= Zlength(ns) && 4 <= Zlength(hs) && Zlength(ns) <= 4294967295 && Zlength(hs) <= 4294967295 && l == Zlength(ns) && 5 <= l && 0 <= off && off <= ending && ending <= Zlength(hs) &&
 h == h@pre+off && z == h@pre+ending && Plan(ns,ms,p,mem0) &&
 0 <= Cut(ms) && Cut(ms) < l && 1 <= p && p <= l && 0 <= mem0 && mem0 < l && 0 <= mem && mem <= mem0 &&
 Memory(mem,mem0) && unsigned_last_nbits(ms+1,32) == Cut(ms) &&
 NoEarlier(hs,ns,off) && EqRange(hs,ns,off,0,mem) &&
 Zlength(bs) == 8 && Zlength(sh) == 256 && Prepared(ns,l,bs,sh) && UCharArray::full(h@pre,off,sublist(0,off,hs)) *
 UCharArray::full(h,Zlength(hs)-off+1,app(sublist(off,Zlength(hs),hs),cons(0,nil))) *
 UCharArray::full(n,Zlength(ns)+1,app(ns,cons(0,nil))) *
 UIntArray::full(byteset,8,bs) * UIntArray::full(shift,256,sh) * has_permission(&ip) * has_permission(&jp) * has_permission(&k) * has_permission(&p0) */
	for (;;)
	{

		/* Update incremental end-of-haystack pointer */
		if (z - h < l)
		{

			size_t grow = l | 63;

/*@ Assert exists bs sh off ending, n == n@pre && nonzero_bytes(hs) && nonzero_bytes(ns) &&
 5 <= Zlength(ns) && 4 <= Zlength(hs) && Zlength(ns) <= 4294967295 && Zlength(hs) <= 4294967295 && l == Zlength(ns) && 5 <= l && 0 <= off && off <= ending && ending <= Zlength(hs) &&
 h == h@pre+off && z == h@pre+ending && Plan(ns,ms,p,mem0) &&
 0 <= Cut(ms) && Cut(ms) < l && 1 <= p && p <= l && 0 <= mem0 && mem0 < l && 0 <= mem && mem <= mem0 &&
 Memory(mem,mem0) && unsigned_last_nbits(ms+1,32) == Cut(ms) &&
 NoEarlier(hs,ns,off) && EqRange(hs,ns,off,0,mem) &&
 Zlength(bs) == 8 && Zlength(sh) == 256 && Prepared(ns,l,bs,sh) && grow == Grow(l) &&
 nonzero_bytes(sublist(ending,Zlength(hs),hs)) &&
 Zlength(sublist(ending,Zlength(hs),hs)) == Zlength(hs)-ending && UCharArray::full(h@pre,ending,sublist(0,ending,hs)) *
 UCharArray::full(z,Zlength(sublist(ending,Zlength(hs),hs))+1,app(sublist(ending,Zlength(hs),hs),cons(0,nil))) *
 UCharArray::full(n,Zlength(ns)+1,app(ns,cons(0,nil))) *
 UIntArray::full(byteset,8,bs) * UIntArray::full(shift,256,sh) * has_permission(&ip) * has_permission(&jp) * has_permission(&k) * has_permission(&p0) */

/*@ Given bs sh off ending */
			const unsigned char *z2 = memchr(z, 0, grow) /*@ where (search_cases) suffix=sublist(ending,Zlength(hs),hs) */;

/*@ Assert exists bs sh off ending, n == n@pre && nonzero_bytes(hs) && nonzero_bytes(ns) &&
 5 <= Zlength(ns) && 4 <= Zlength(hs) && Zlength(ns) <= 4294967295 && Zlength(hs) <= 4294967295 && l == Zlength(ns) && 5 <= l && 0 <= off && off <= ending && ending <= Zlength(hs) &&
 h == h@pre+off && z == h@pre+ending && Plan(ns,ms,p,mem0) &&
 0 <= Cut(ms) && Cut(ms) < l && 1 <= p && p <= l && 0 <= mem0 && mem0 < l && 0 <= mem && mem <= mem0 &&
 Memory(mem,mem0) && unsigned_last_nbits(ms+1,32) == Cut(ms) &&
 NoEarlier(hs,ns,off) && EqRange(hs,ns,off,0,mem) &&
 Zlength(bs) == 8 && Zlength(sh) == 256 && Prepared(ns,l,bs,sh) && grow == Grow(l) &&
 ((z2 == 0 && grow <= Zlength(hs)-ending) ||
 (z2 == h@pre+Zlength(hs) && Zlength(hs)-ending < grow)) && UCharArray::full(h@pre,off,sublist(0,off,hs)) *
 UCharArray::full(h,Zlength(hs)-off+1,app(sublist(off,Zlength(hs),hs),cons(0,nil))) *
 UCharArray::full(n,Zlength(ns)+1,app(ns,cons(0,nil))) *
 UIntArray::full(byteset,8,bs) * UIntArray::full(shift,256,sh) * has_permission(&ip) * has_permission(&jp) * has_permission(&k) * has_permission(&p0) */
			if (z2)
			{
				z = z2;
				if (z - h < l)
					return 0;
			}
			else
				z += grow;
		}

		

/*@ Assert exists bs sh off ending, n == n@pre && nonzero_bytes(hs) && nonzero_bytes(ns) &&
 5 <= Zlength(ns) && 4 <= Zlength(hs) && Zlength(ns) <= 4294967295 && Zlength(hs) <= 4294967295 && l == Zlength(ns) && 5 <= l && 0 <= off && off <= ending && ending <= Zlength(hs) &&
 h == h@pre+off && z == h@pre+ending && Plan(ns,ms,p,mem0) &&
 0 <= Cut(ms) && Cut(ms) < l && 1 <= p && p <= l && 0 <= mem0 && mem0 < l && 0 <= mem && mem <= mem0 &&
 Memory(mem,mem0) && unsigned_last_nbits(ms+1,32) == Cut(ms) &&
 NoEarlier(hs,ns,off) && EqRange(hs,ns,off,0,mem) &&
 Zlength(bs) == 8 && Zlength(sh) == 256 && Prepared(ns,l,bs,sh) && off+l <= ending &&
 0 <= Znth(l-1,app(sublist(off,Zlength(hs),hs),cons(0,nil)),0) && Znth(l-1,app(sublist(off,Zlength(hs),hs),cons(0,nil)),0) < 256 &&
 0 <= Znth(l-1,app(sublist(off,Zlength(hs),hs),cons(0,nil)),0)/32 &&
 Znth(l-1,app(sublist(off,Zlength(hs),hs),cons(0,nil)),0)/32 < 8 && UCharArray::full(h@pre,off,sublist(0,off,hs)) *
 UCharArray::full(h,Zlength(hs)-off+1,app(sublist(off,Zlength(hs),hs),cons(0,nil))) *
 UCharArray::full(n,Zlength(ns)+1,app(ns,cons(0,nil))) *
 UIntArray::full(byteset,8,bs) * UIntArray::full(shift,256,sh) * has_permission(&ip) * has_permission(&jp) * has_permission(&k) * has_permission(&p0) */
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

/*@ Inv Assert exists bs sh off ending, n == n@pre && nonzero_bytes(hs) && nonzero_bytes(ns) &&
 5 <= Zlength(ns) && 4 <= Zlength(hs) && Zlength(ns) <= 4294967295 && Zlength(hs) <= 4294967295 && l == Zlength(ns) && 5 <= l && 0 <= off && off <= ending && ending <= Zlength(hs) &&
 h == h@pre+off && z == h@pre+ending && Plan(ns,ms,p,mem0) &&
 0 <= Cut(ms) && Cut(ms) < l && 1 <= p && p <= l && 0 <= mem0 && mem0 < l && 0 <= mem && mem <= mem0 &&
 Memory(mem,mem0) && unsigned_last_nbits(ms+1,32) == Cut(ms) &&
 NoEarlier(hs,ns,off) && EqRange(hs,ns,off,0,mem) &&
 Zlength(bs) == 8 && Zlength(sh) == 256 && Prepared(ns,l,bs,sh) && off+l <= ending &&
 0 <= k && k <= l && Cut(ms) <= k && mem <= k &&
 EqRange(hs,ns,off,Max2(Cut(ms),mem),k) && UCharArray::full(h@pre,off,sublist(0,off,hs)) *
 UCharArray::full(h,Zlength(hs)-off+1,app(sublist(off,Zlength(hs),hs),cons(0,nil))) *
 UCharArray::full(n,Zlength(ns)+1,app(ns,cons(0,nil))) *
 UIntArray::full(byteset,8,bs) * UIntArray::full(shift,256,sh) * has_permission(&ip) * has_permission(&jp) * has_permission(&p0) */
		for (k = ((ms + 1) > ( mem) ? (ms + 1) : ( mem)); n[k] && n[k] == h[k]; k++)
			;
		if (n[k])
		{
			h += k - ms;
			mem = 0;
			continue;
		}

		/* Compare left half */

/*@ Inv Assert exists bs sh off ending, n == n@pre && nonzero_bytes(hs) && nonzero_bytes(ns) &&
 5 <= Zlength(ns) && 4 <= Zlength(hs) && Zlength(ns) <= 4294967295 && Zlength(hs) <= 4294967295 && l == Zlength(ns) && 5 <= l && 0 <= off && off <= ending && ending <= Zlength(hs) &&
 h == h@pre+off && z == h@pre+ending && Plan(ns,ms,p,mem0) &&
 0 <= Cut(ms) && Cut(ms) < l && 1 <= p && p <= l && 0 <= mem0 && mem0 < l && 0 <= mem && mem <= mem0 &&
 Memory(mem,mem0) && unsigned_last_nbits(ms+1,32) == Cut(ms) &&
 NoEarlier(hs,ns,off) && EqRange(hs,ns,off,0,mem) &&
 Zlength(bs) == 8 && Zlength(sh) == 256 && Prepared(ns,l,bs,sh) && off+l <= ending && 0 <= k && k <= Cut(ms) &&
 EqRange(hs,ns,off,Max2(Cut(ms),mem),l) && EqRange(hs,ns,off,k,Cut(ms)) &&
 UCharArray::full(h@pre,off,sublist(0,off,hs)) *
 UCharArray::full(h,Zlength(hs)-off+1,app(sublist(off,Zlength(hs),hs),cons(0,nil))) *
 UCharArray::full(n,Zlength(ns)+1,app(ns,cons(0,nil))) *
 UIntArray::full(byteset,8,bs) * UIntArray::full(shift,256,sh) * has_permission(&ip) * has_permission(&jp) * has_permission(&p0) */
		for (k = ms + 1; k > mem && n[k - 1] == h[k - 1]; k--)
			;
		if (k <= mem)
			return (char *)h;
		h += p;
		mem = mem0;
	}
}
