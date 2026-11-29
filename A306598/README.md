# A306598: the circulant determinant of the divisors

**Status: proved, and checked by Lean** (`SmallTrueThings/A306598.lean`, theorem `A306598.a306598`). November 29 2026.

## The conjecture

[A306598](https://oeis.org/A306598) (Rémy Sigrist, 2019) is 1, −3, −8, 49, −24, −960, −48, −3375, 676, …: a(n) is
the determinant of the circulant matrix whose first column is the divisors of n in increasing order. For n = 12 the
entry shows the 6 × 6 matrix with first column 1, 2, 3, 4, 6, 12, each column the one before shifted down by one.

Among the formulas, unattributed and so presumably the author's:

> Apparently, a(n) > 0 iff n is a square.

The entry says it with "apparently" rather than "conjecture", which may be why no other project has picked it up.

## The proof

Let d_0 < d_1 < … < d_(m−1) be the divisors of n, m = τ(n), and f(z) = Σ d_i z^i.

1. **Eigenvalues.** Over ℂ a circulant is diagonalized by the Vandermonde matrix of the m-th roots of unity, so
   det = ∏_(j<m) f(ω^j), ω = e^(2πi/m). (Row j of the Vandermonde matrix times the circulant is f(ω^j) times row j.)
2. **Conjugate pairs.** The coefficients are real, so f(ω^(−j)) = conj f(ω^j). The factors j and −j pair into
   |f(ω^j)|² ≥ 0, leaving j = 0, which gives f(1) = σ(n) > 0, and, when m is even, j = m/2, which gives
   f(−1) = (d_0 − d_1) + (d_2 − d_3) + … < 0 because the divisors increase.
3. **No factor is zero** (the Eneström–Kakeya argument). Suppose f(z) = 0 with z^m = 1 and z ≠ 1. Then
   0 = (1 − z) f(z) = (d_0 − d_(m−1)) + Σ_(i=1..m−1) (d_i − d_(i−1)) z^i. The positive weights c_i = d_i − d_(i−1) add
   up to d_(m−1) − d_0, so taking real parts, Σ c_i (1 − Re z^i) = 0. Every term is ≥ 0, so Re z = 1, and since
   |z| = 1, z = 1. Contradiction.

So det ≠ 0, and its sign is that of f(−1)^[m even]: positive exactly when τ(n) is odd. Finally τ(n) is odd exactly
when n is a square, because d ↦ n/d pairs the divisors below √n with those above. ∎

The proof never uses that the d_i are divisors, only that they are positive and increase: **the circulant
determinant of any increasing positive sequence of length m is nonzero, with sign (−1)^(m+1).** The divisors enter
only through the parity of τ(n). Robert Israel's two comments on the entry (a(n) is divisible by σ(n), and by
σ(n) times the alternating divisor sum A071324(n) when n is not a square) are the factors f(1) and f(−1) of step 2.

## What was checked by computation

`check.py` computes a(n) exactly (Bareiss elimination over the integers) and confirms a(12) = −2247392 from the
entry, and that a(n) ≠ 0 and a(n) > 0 iff n is a square for every n ≤ 100000, and for six larger n with up to 360
divisors (720720, 5045040, 1081080, 3603600, 44100, 2073600). The entry's own data goes to n = 10000.

## What Lean checks

`A306598.a306598`: for every n > 0, with D the determinant over ℤ of `Matrix.circulant` applied to the divisors of n
listed in increasing order (`n.divisors.orderEmbOfFin`), D ≠ 0 and (0 < D ↔ IsSquare n). Mathlib's circulant has
entry (i, j) equal to v(i − j), so its first column is v, as on the entry. The statement has no hypotheses beyond
n > 0, so there is nothing to be vacuous about.

The general fact is `A306598.sign_det`: for any real d with d_i > 0 and d_i < d_(i+1), the complex circulant
determinant is a nonzero real r with 0 < r ↔ m odd. Along the way the file proves the eigenvalue formula
`det_circulant` (not in Mathlib) and `card_divisors_odd_iff` (τ(n) is odd iff n is a square, also not found in
Mathlib). `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`.

What Lean does not check: that `orderEmbOfFin` of `Nat.divisors` with Mathlib's `circulant` is the matrix the
entry means. The n = 12 example on the entry, which `check.py` reproduces with the same convention, is the evidence.

## Novelty checks (November 29 2026)

1. **The entry and its links.** Read on the GitHub mirror of the OEIS data (oeisdata, November 27). No proof and no
   claim that it is true; Israel's divisibility comments, and the Wikipedia link on circulant matrices.
2. **A corollary of something on the entry?** The eigenvalue formula behind Israel's comments is standard, and with
   it the non-square case needs only f(−1) < 0. But the claim also needs that no eigenvalue is zero, which nothing
   on the entry says. The proof is short and uses classical tools; a specialist would call it routine.
3. **Web search** ("circulant matrix divisors of n determinant positive if and only if n is a square", and the
   A-number): no proof found. The nearest is a chapter in the Springer series Operator Theory: Advances and
   Applications, "On the Positivity of Circulant and Skew-Circulant Determinants", which gives general conditions
   for the sign of a circulant determinant. It was not read, so it may contain the increasing-sequence fact above.
4. **trureturing and open-math-agents:** no issue, pull request or file for A306598, checked before the proof and
   again before publishing.

## Draft OEIS comment

> The conjecture a(n) > 0 iff n is a square is true, and a(n) is never 0. a(n) = Product_{j=0..t-1} f(w^j), where
> t = A000005(n), w = exp(2*Pi*i/t) and f(z) = Sum_k d_k z^k over the divisors d_0 < ... < d_{t-1}. No factor
> vanishes (for z^t = 1, z != 1, (1-z)f(z) = 0 would give Sum_{k>=1} (d_k - d_{k-1})(1 - Re z^k) = 0, forcing
> z = 1), conjugate factors pair to positive numbers, f(1) = sigma(n) > 0, and for even t, f(-1) = -A071324(n) < 0.
> So sign(a(n)) = (-1)^(t+1). Proof found by an AI (Claude, Anthropic) and checked in Lean 4 with Mathlib; see
> https://github.com/linustalacko/small-true-things/tree/main/A306598
