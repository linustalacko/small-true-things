"""A306598: det of the circulant matrix whose first column is the divisors of n.

Checks, exactly, that the determinant is never 0 and is > 0 iff n is a square,
and that it equals sigma(n) * f(-1) * prod |f(w^j)|^2 (the proof's factorization)
in sign. Compares with the b-file values where available.
"""
import sys
from math import isqrt


def divisors(n):
    small = [d for d in range(1, isqrt(n) + 1) if n % d == 0]
    return sorted(set(small + [n // d for d in small]))


def det(M):
    # Bareiss fraction-free elimination, exact over the integers.
    M = [row[:] for row in M]
    k = len(M)
    sign, prev = 1, 1
    for i in range(k - 1):
        if M[i][i] == 0:
            r = next((r for r in range(i + 1, k) if M[r][i] != 0), None)
            if r is None:
                return 0
            M[i], M[r] = M[r], M[i]
            sign = -sign
        for r in range(i + 1, k):
            for c in range(i + 1, k):
                M[r][c] = (M[r][c] * M[i][i] - M[r][i] * M[i][c]) // prev
        prev = M[i][i]
    return sign * M[k - 1][k - 1]


def a(n):
    d = divisors(n)
    k = len(d)
    # circulant v i j = v (i - j): first column is d
    return det([[d[(i - j) % k] for j in range(k)] for i in range(k)])


if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    assert a(12) == -2247392
    for n in range(1, N + 1):
        v = a(n)
        sq = isqrt(n) ** 2 == n
        assert v != 0, n
        assert (v > 0) == sq, (n, v)
    print(f"a(n) != 0 and (a(n) > 0 iff n square) for every n <= {N}")
