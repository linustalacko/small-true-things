# A304799 and its family: the complementary equation a(n) = b(h·n) + b(k·n)

**Status: proved, and checked by Lean** (`SmallTrueThings/A304799.lean`, theorems `A304799.kimberling_a`,
`kimberling_b`, `kimberling_diff`, `kimberling_kb`). November 30 2026. For claims (3) and (4) below, Lean proves
that every difference lies in the stated set; that every value in the set actually occurs is checked by computation
only, except where noted.

## The conjecture

Take two strictly increasing sequences a and b that between them contain every positive integer exactly once, with
b(0) = 1 and

  a(n) = b(h·n) + b(k·n) for every n ≥ 0,

where 1 ≤ h < k. The equation looks ahead (b(k·n) comes later than b(n)), but Kimberling and Moses showed that it
still has exactly one solution. For h = 1, k = 2 it begins a = 2, 7, 10, 14, 18, 23, … and b = 1, 3, 4, 5, 6, 8, ….

[A304799](https://oeis.org/A304799) (Clark Kimberling, 2018) gives the guide to the family, eighteen entries from
A304799 to A304816 for nine pairs (h, k), and says "Empirically": with s = h + k,

1. a(n) − (s+1)n takes exactly the values 2 and 3;
2. s·b(n) − (s+1)n takes exactly the values s − 1, s, …, 2s − 1;
3. a(n) − a(n−1) takes exactly the values s, s + 1, s + 2;
4. k·b(n) − b(k·n) takes exactly the values k − 2, k − 1, …, 2k − 2.

The other entries of the family repeat (1) and (2) for their own (h, k). So a(n) stays within one of
(s+1)n + 2.5 forever, for every h and k.

## The proof

Write s = h + k and S = s + 1. Note s ≥ 3.

**Counting.** Every positive integer up to y is an a or a b. So if exactly t of the a's and exactly u of the b's are
at most y, then y = t + u. Apply this at y = b(m): the b's up to it are b(0), …, b(m), so

  b(m) = m + 1 + t, where t is the number of a's below b(m). (∗)

**Induction.** Suppose S·j + 2 ≤ a(j) ≤ S·j + 3 for every j < n. Take any m ≤ k·n. Then b(m) ≤ b(k·n) < a(n), so the
a's below b(m) are a(0), …, a(t−1) with t ≤ n.

- *Upper bound on b(m).* If t ≥ 1, then a(t−1) < b(m), and a(t−1) ≥ S(t−1) + 2 by the hypothesis. With (∗) this
  gives s·t + 1 ≤ m, so s·b(m) = s(m + 1 + t) ≤ S·m + 2s − 1. If t = 0 the same bound is immediate.
- *Lower bound on b(m).* If t < n, then b(m) < a(t) ≤ S·t + 3; with (∗), m ≤ s·t + 1, so s·b(m) ≥ S·m + s − 1. If
  t = n, then (∗) gives b(m) = m + 1 + n and m ≤ k·n ≤ s·n does the same.

So S·m + s − 1 ≤ s·b(m) ≤ S·m + 2s − 1 for m = h·n and m = k·n. Adding the two, and using h·n + k·n = s·n,

  S·s·n + 2s − 2 ≤ s·a(n) ≤ S·s·n + 4s − 2.

Divide by s. Since 0 < 2/s < 1, the integer a(n) lies between S·n + 2 and S·n + 3. This closes the induction and
proves the inclusion in claim 1; the window above, now true for every m, is the inclusion in claim 2.

**The rest.** Claim 3 follows from claim 1 by subtracting neighbours, and claim 4 from claim 2: s times
k·b(n) − b(kn) lies between s(k − 2) − (k − 1) and s(2k − 1) − (k − 1), and k − 1 < s.

**Every value occurs** in claims 1 and 2. a(0) = 2 and b(0) = 1. Since 2 is an a, b(1) ≥ 3, and the window gives
b(m) = m + 2 for 1 ≤ m ≤ s; hence a(1) = b(h) + b(k) = s + 4 = S + 3, and since s + 4 is an a, b(s+1) = s + 3. So
s·b(m) − S·m = 2s − m for m = 1, …, s + 1, which runs through all of 2s − 1, …, s − 1. For claim 3, a(1) − a(0) = s + 2
always; check.py finds s and s + 1 for every pair it tried, but the general reason is not written here.

The idea in one line: the a's are evenly spread to within one, so counting tells where each b is to within a
fraction, and the two b's that make a(n) are far enough ahead to pin a(n) down, but not so far as to need a(n) itself.

## What was checked, and how

| Check | Result |
|---|---|
| `python3 A304799/check.py 12 20000` | Builds the solution for every 1 ≤ h < k ≤ 12 (66 pairs) up to n = 20000 and finds all four claims exactly as stated, as sets; prints where the difference s first occurs |
| `lake build` | Compiles; `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound` for the four theorems and `example_24` |

The Lean theorems take any h, k with 1 ≤ h < k and any a, b with the rules of the entry (`A304799.Rules`: both
strictly increasing, every x ≥ 1 is a value of one of them, no value of a is a value of b, b(0) = 1,
a(n) = b(h·n) + b(k·n)). They prove:

- `kimberling_a`: every a(n) is (s+1)n + 2 or (s+1)n + 3, and both happen (n = 0, n = 1);
- `kimberling_b`: every s·b(m) is (s+1)m + v with s − 1 ≤ v ≤ 2s − 1, and every such v happens;
- `kimberling_diff`: s ≤ a(n+1) − a(n) ≤ s + 2;
- `kimberling_kb`: k − 2 ≤ k·b(n) − b(kn) ≤ 2k − 2, in the integers.

`example_24` builds an explicit solution for h = 2, k = 4 (the periodic one Kimberling and Moses found, their
Theorem 3) and checks every rule for it, so the hypotheses can be met. That the rules have a solution for every h, k
is their Theorem 1 and is not formalized here.

What Lean does not check: that every value in claims 3 and 4 occurs (check.py does, for 66 pairs), and that
`Rules` is what the entry means (it is the entry's definition, read literally).

## Novelty checks

- **The entries.** A304799 to A304816 all state their claims as "Empirically". A304799 links C. Kimberling and
  P. J. C. Moses, *Complementary equations with advanced subscripts*, J. Integer Sequences 24 (2021), Article
  21.3.3, which was read in full. It proves claim 1 and the b-part for **h = 1, k = 2** (their Theorem 17, a proof
  they credit to MathOverflow), by the same kind of counting used here, and solves **h = 2, k = 4** exactly
  (Theorem 3, a periodic formula). It states nothing for the other pairs, and its Conjecture 6 is about a different
  family, a(n) = b(hn) + b(khn) with h ≥ 2. So for (1, 2) and (2, 4) the claims were already known; what is new here,
  as far as was found, is the statement for every pair, including the seven others that have entries, and claims
  (3) and (4).
- **Formulas on the entries.** None implies the claims.
- **Web.** Searches for the complementary equation a(n) = b(n) + b(2n) and for b(hn) + b(kn) found the paper above,
  Kimberling's 2007 survey *Complementary equations* (other families, such as b(n) = a(jn) + kn), and arXiv
  2611.36931 (Walnut proofs for linear complementary equations with backward shifts and a different conjecture of
  Kimberling and Moses). No proof of the general statement.
- **Other machine projects.** No issue, pull request or file for any of A304799–A304816 in
  the-omega-institute/trureturing or lefttosolve2/open-math-agents (issue and code search, November 30 2026).

## Draft OEIS comment

For A304799 (and, adapted, its siblings):

> The empirical claims (1)–(2), and the inclusions in (3)–(4), hold for every 1 <= h < k. Proof: if t a's lie below
> b(m) then b(m) = m + 1 + t; by induction on n, this pins (h+k)*b(m) - (h+k+1)*m to [h+k-1, 2h+2k-1] for m <= k*n,
> and adding the bounds at m = h*n and m = k*n gives (h+k+1)*n + 2 <= a(n) <= (h+k+1)*n + 3. The proof was found by
> an AI (Claude, Anthropic) and checked in Lean; see https://github.com/linustalacko/small-true-things/tree/main/A304799.

Not submitted; that is a decision for a human.
