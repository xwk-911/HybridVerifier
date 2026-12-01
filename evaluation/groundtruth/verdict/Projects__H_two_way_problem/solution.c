typedef unsigned int size_t;
int memcmp(const void *a, const void *b, size_t count)
;
void *memchr(const void *s, int c, size_t count)
;
static char *twoway_strstr( const unsigned char *h, const unsigned char *n)
{
	const unsigned char *z;
	size_t l, ip, jp, k, p, ms, p0, mem, mem0;
	size_t byteset[32 / 4] = {0};
	size_t shift[256] = {0};
	for (l = 0; n[l] && h[l]; l++)
	{
		byteset[(size_t)n[l] / (8 * 4)] =
			byteset[(size_t)n[l] / (8 * 4)] |
			((size_t)1 << ((size_t)n[l] % (8 * 4)));
		shift[n[l]] = l + 1;
	}
	if (n[l])
		return 0;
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
	if (memcmp(n, n + p, ms + 1))
	{
		mem0 = 0;
		p = ((ms) > ( l - ms - 1) ? (ms) : ( l - ms - 1)) + 1;
	}
	else
		mem0 = l - p;
	mem = 0;
	z = h;
	for (;;)
	{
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
		for (k = ((ms + 1) > ( mem) ? (ms + 1) : ( mem)); n[k] && n[k] == h[k]; k++)
			;
		if (n[k])
		{
			h += k - ms;
			mem = 0;
			continue;
		}
		for (k = ms + 1; k > mem && n[k - 1] == h[k - 1]; k--)
			;
		if (k <= mem)
			return (char *)h;
		h += p;
		mem = mem0;
	}
}
