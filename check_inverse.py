"""Independent finite cross-checks for inverse.py. Python 3, standard library."""
from bisect import bisect_left
from collections import Counter
from math import isqrt
from inverse import fresh, inverse, rows, sieve, linear_pieces


def check(condition, *description):
    if not condition:
        raise AssertionError(description)


def reference(limit):
    # Direct multiples sieve. It does not factor inputs or use the inverse formula.
    vals = [[] for _ in range(limit+1)]
    for divisor in range(2, limit+1):
        for n in range(divisor, limit+1, divisor):
            a = vals[n]
            a.append((a[-1] if a else 0)+divisor)
    return vals


def check_forward(limit=4096):
    oracle = reference(limit)
    expected = {}
    total = 0
    for n, values in enumerate(oracle):
        new = [N for N in values if N not in expected]
        check(fresh(n) == new, "new values", n)
        for N in values:
            expected.setdefault(N, n)
        total += len(new)
    print("Individual indices through", limit, "distinct sums", total)


def check_batch(limit=50000):
    oracle = reference(limit)
    expected = {}
    cuts = {0, 1, 2, 3, 4, 6, 7, 9, 12, 16, 32, 35, 63, 96, 100, 127, 128,
            129, 256, 299, 512, 1000, 2000, 4000, 8192, 16384, limit}
    sizes = 0
    for n, values in enumerate(oracle):
        for N in values:
            expected.setdefault(N, n)
        if n in cuts:
            top = max(expected, default=0) + 5
            result = inverse(n, list(range(top)) + [1, 1, 1, 4, 4])
            check(result == [(N, expected.get(N)) for N in range(top)], "batch", n)
            sizes += top
    print("Caps", len(cuts), "queries", sizes, "last cap", limit,
          "distinct sums", len(expected))


def check_structure(limit=10000):
    _, ps = sieve(isqrt(limit))
    # Largest prime by an independent pass through multiples.
    largest = [1]*(limit+1)
    for q in range(2, limit+1):
        if largest[q] == 1:
            for b in range(q, limit+1, q):
                largest[b] = q
    seen = Counter()
    actual = [[] for _ in range(limit+1)]
    for b, p, ds in rows(limit, ps):
        check(p == largest[b], "largest", b)
        check(ds == [u for u in range(1,b+1) if b % u == 0], "divisors", b)
        seen[b] += 1
        for A, B, lo, hi in linear_pieces(limit, b, p, ds):
            for q in range(lo, hi+1):
                if largest[q] == q:
                    actual[b*q].append(A+B*q)
    cofactors = [b for b in range(1,limit+1) if b*max(2,largest[b]) <= limit]
    check(seen == Counter(cofactors), "cofactor coverage")
    oracle = reference(limit)
    for m in range(2,limit+1):
        start = sum(d for d in range(2,largest[m]) if m % d == 0) + largest[m]
        check(sorted(actual[m]) == oracle[m][bisect_left(oracle[m], start):], "row cut", m)
    print("Cofactors", len(seen), "all cuts reaching the largest prime through", limit)


if __name__ == "__main__":
    check_structure()
    check_batch()
    check_forward()
    print("All comparisons passed.")
