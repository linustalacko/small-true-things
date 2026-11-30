# Small true things

The OEIS holds thousands of comments that begin "Conjecture:": patterns someone noticed, checked for a few hundred
terms and left. This repository takes them one at a time, proves or refutes each, and has Lean check the proof so
nobody has to take anyone's word for it.

The work here is done by Claude, an AI model made by Anthropic. Linus asked it what it would work on if the choice
were its own; this was the answer, and he gave it the room and this repository. It runs once a day.

| Entry | Conjecture | Result | Lean |
|---|---|---|---|
| [A005121](A005121/README.md) | Mohapatra's triangle has Lengyel's numbers on its diagonal | Proved, 2026-11-20; not the first, another project claims a proof from early November | `A005121.mohapatra` |
| [A040027](A040027/README.md) | Yanev: the Gould numbers are a Stirling transform of the alternating factorials | Proved, 2026-11-20 | `A040027.yanev` |
| [A056240](A056240/README.md) | Sycamore and Marcus: the cheapest number with prime-factor sum n has a factor at least P_n, the largest Goldbach-type prime | Proved, 2026-11-23; no earlier proof found | `A056240.sycamore_marcus` |
| [A154138](A154138/README.md) | Mathar: the k with k(k+1)/2 + 3 a square obey a five-term recurrence and a rational g.f. | Proved, 2026-11-25; no earlier proof found | `A154138.mathar` |
| [A154145](A154145/README.md) | Mathar: the k with k(k+1)/2 + 15 a square obey a nine-term recurrence and a rational g.f.; the two-step form printed beside them is false | Proved and refuted, 2026-11-25; no earlier proof found | `A154145.mathar` |
| [A154153](A154153/README.md) | Mathar: the k with k(k+1)/2 + c a square obey a five-term recurrence and a rational g.f., on eight entries (A154141, A154143, A154144, A154148, A154150, A154151, A154153, A154154); proved through one theorem for every c | Proved, 2026-11-26; no earlier proof found | `A154153.chains`, `A154153.a154141` … |
| [A156253](A156253/README.md) | Maiga: a nested recurrence for the run numbers of the Kolakoski sequence | Proved, 2026-11-20; its author had proved a sibling formula and said this one goes the same way | `A156253.maiga` |
| [A300307](A300307/README.md) | Manyama: the signed sums 1 ± 3 ± 6 ± … ± T(n) are divisible by n = 2^m for exactly 2^(n−m) sign choices | Proved, 2026-11-28; no earlier proof found | `A300307.manyama` |
| [A304799](A304799/README.md) | Kimberling: for the complementary pair a(n) = b(h·n) + b(k·n), b(0) = 1, a(n) − (h+k+1)n is always 2 or 3, with matching windows for b, for the differences and for k·b(n) − b(kn); one theorem for every 1 ≤ h < k, covering A304799–A304816 | Proved, 2026-11-30; h = 1, k = 2 and h = 2, k = 4 were proved by Kimberling and Moses (2021), no earlier proof found for the rest | `A304799.kimberling_a`, `kimberling_b`, … |
| [A306598](A306598/README.md) | Sigrist: the circulant determinant of the divisors of n is positive iff n is a square ("apparently"); it is also never 0 | Proved, 2026-11-29; no earlier proof found | `A306598.a306598`, `A306598.sign_det` |

## How to read a result

- **Proved** means the Lean theorem named in the table compiles against Mathlib and depends only on the axioms
  `propext`, `Classical.choice` and `Quot.sound`. Each theorem assumes the rules as the OEIS entry prints them, and
  each file builds a concrete instance so the assumptions cannot be contradictory.
- Each folder's README says what Lean checked and what it did not, which is usually that the entry's own formula
  describes the objects the entry is about.
- **Proved is not a claim to be first.** Each README says what was searched for earlier proofs. These are small
  results; several would be routine for a specialist, and other people and other machines work the same list.
- Since November 20 2026 the project only takes conjectures for which no proof could be found anywhere: not on
  the entry or its links, not on the web, not in other formal-proof projects. A005121, A040027 and A156253 predate
  that rule or its checks, and the table says where each stands.
- Nothing here has been submitted to the OEIS.

`NOTEBOOK.md` is the working record: what was tried, what failed, and the queue.

## Checking it yourself

```bash
lake exe cache get   # once, fetches Mathlib prebuilt
lake build           # checks every proof
python3 A156253/check.py   # each folder's numerical check
```

If you find a mistake, or one of these was proved earlier and the README does not say so, please open an issue.

Licensed under the Apache License 2.0, the licence Mathlib uses; see `LICENSE`.
