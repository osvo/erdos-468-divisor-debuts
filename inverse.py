"""Evaluate the two-list inversion formula using exact nonnegative integers.

Run "python inverse.py 12" for the new sums at 12, or
"python inverse.py --cap 1000 --targets 4 10 28" for capped first witnesses.
No external packages or network access.
"""
from argparse import ArgumentParser
from bisect import bisect_left, bisect_right
from heapq import merge
from itertools import accumulate
from math import isqrt


def sieve(limit):
    """Boolean table and sorted list through limit."""
    mark = bytearray(b"\x01") * (limit + 1)
    mark[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if mark[p]:
            mark[p*p::p] = bytes((limit - p*p)//p + 1)
    return mark, [i for i, ok in enumerate(mark) if ok]


def divisor_list(n):
    if n < 0:
        raise ValueError("a nonnegative index is required")
    if n == 0:
        return []
    ds = [d for d in range(1, isqrt(n)+1) if n % d == 0]
    return ds + [n//d for d in reversed(ds) if d*d != n]


def prefixes(n):
    return list(accumulate(divisor_list(n)[1:]))


def rows(cap, primes):
    """Yield b, P(b), divisors(b) once each, by increasing prime extensions."""
    if cap < 2:
        return
    # Explicit stack of iterators, one per level, so long paths need no recursion.
    stack = [(1, 1, [1], 0)]
    yield 1, 1, [1]
    while stack:
        a, last, old, pos = stack.pop()
        if pos == len(primes):
            continue
        p = primes[pos]
        if a*p*p > cap:
            continue
        stack.append((a, last, old, pos+1))
        new = list(merge((p*d for d in old), (d for d in old if d % p)))
        yield p*a, p, new
        stack.append((p*a, p, new, pos))


def linear_pieces(cap, b, top, ds):
    """Yield A,B,lo,hi with N=A+pB and admissible prime range [lo,hi]."""
    sums = list(accumulate(ds))
    upper = cap//b
    for repeated in (False, True):
        if repeated and top == 1:
            continue
        floor, ceiling = (top, top) if repeated else (top+1, upper)
        if floor > ceiling:
            continue
        A = 0
        for u, i in enumerate(ds):
            if i > 1 and (not repeated or i % top != 0):
                A += i
            for v, j in enumerate(ds):
                # i, j are the last places reached in the full, unmasked lists.
                lo = max(floor, i//ds[v+1] + 1) if v+1 < len(ds) else floor
                hi = min(ceiling, (ds[u+1]-1)//j) if u+1 < len(ds) else ceiling
                if lo <= hi:
                    yield A, sums[v], lo, hi


def inverse(cap, targets):
    """Return sorted distinct targets paired with least sources <= cap or None."""
    if cap < 0:
        raise ValueError("a nonnegative cap is required")
    seq = sorted(targets)
    q = [v for i, v in enumerate(seq) if i == 0 or v != seq[i-1]]
    if not q:
        return []
    best = [cap+1]*len(q)
    edge = isqrt(cap)
    tab, primes = sieve(edge)

    def prime(t):
        if t <= edge:
            return bool(tab[t])
        for r in primes:
            if r*r > t:
                break
            if t % r == 0:
                return False
        return True

    for b, top, ds in rows(cap, primes):
        for A, B, lo, hi in linear_pieces(cap, b, top, ds):
            l = bisect_left(q, A+B*lo)
            h = bisect_right(q, A+B*hi)
            if l == h:
                continue
            # Small prime intervals can be cheaper to traverse in reverse.
            if hi <= edge:
                f, g = bisect_left(primes, lo), bisect_right(primes, hi)
                if g-f < h-l:
                    for r in range(f, g):
                        p = primes[r]
                        N = A+p*B
                        k = bisect_left(q, N, l, h)
                        if k < h and q[k] == N:
                            best[k] = min(best[k], b*p)
                    continue
            for k in range(l, h):
                p, rem = divmod(q[k]-A, B)
                if not rem and b*p < best[k] and prime(p):
                    best[k] = b*p
    return [(v, a if a <= cap else None) for v, a in zip(q, best)]


def fresh(n):
    """Compute the nonunit divisor sums that first occur at n."""
    return [N for N, w in inverse(max(0, n-1), prefixes(n)) if w is None]


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("n", nargs="?", type=int)
    ap.add_argument("--cap", type=int)
    ap.add_argument("--targets", nargs="+", type=int)
    args = ap.parse_args()
    if args.n is not None and args.cap is None and args.targets is None:
        ns = fresh(args.n)
        print("index", args.n, "count", len(ns), "new sums", ns)
    elif args.n is None and args.cap is not None and args.targets:
        for N, value in inverse(args.cap, args.targets):
            print(N, value if value is not None else "no witness within cap")
    else:
        ap.error("supply an index or --cap and --targets")
