"""Kimberling's complementary equation a(n) = b(h*n) + b(k*n), b(0) = 1 (A304799 to A304816).

Checks, for every 1 <= h < k <= K and n up to N, the four empirical claims on A304799 with s = h + k:
  (1) a(n) - (s+1)n is 2 or 3, and both occur;
  (2) s*b(n) - (s+1)n runs over exactly s-1, ..., 2s-1;
  (3) a(n) - a(n-1) runs over exactly s, s+1, s+2;
  (4) k*b(n) - b(k*n) runs over exactly k-2, ..., 2k-2.
"""
import sys

def solve(h, k, N):
    a, b = [2], [1]            # b(0) = 1 forces a(0) = 2
    A = {2}
    x = 3                      # next integer not yet placed
    for n in range(1, N + 1):
        while len(b) <= k * n:  # every integer between a(n-1) and b(kn) is a b, since a(n) > b(kn)
            while x in A:
                x += 1
            b.append(x); x += 1
        an = b[h * n] + b[k * n]
        assert an >= x, (h, k, n)
        a.append(an); A.add(an)
    while x < a[-1]:           # the b's below a(N)
        if x not in A:
            b.append(x)
        x += 1
    return a, b

def main(K=12, N=20000):
    for k in range(2, K + 1):
        for h in range(1, k):
            s = h + k
            a, b = solve(h, k, N)
            assert not set(a) & set(b) and sorted(a + b)[: a[-1] - 1] == list(range(1, a[-1]))
            c1 = {a[n] - (s + 1) * n for n in range(len(a))}
            c2 = {s * b[n] - (s + 1) * n for n in range(len(b))}
            c3 = {a[n] - a[n - 1] for n in range(1, len(a))}
            c4 = {k * b[n] - b[k * n] for n in range(len(b) // k)}
            ok = (c1 == {2, 3} and c2 == set(range(s - 1, 2 * s)) and c3 == {s, s + 1, s + 2}
                  and c4 == set(range(k - 2, 2 * k - 1)))
            if not ok:
                print("FAIL", h, k, c1, c2, c3, c4); sys.exit(1)
            # where (3)'s difference s first occurs (Lean proves s+1 and s+2 occur at n = 2, 1)
            first = min(n for n in range(1, len(a)) if a[n] - a[n - 1] == s)
            print(f"h={h} k={k}: all four claims hold for n <= {N}; first difference s at n = {first}")
    print("ok")

if __name__ == "__main__":
    main(*map(int, sys.argv[1:]))
