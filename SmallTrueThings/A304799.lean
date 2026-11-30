/-
A304799 and its family: the complementary equation a(n) = b(h·n) + b(k·n).

The OEIS entry A304799 (Clark Kimberling, 2018) defines complementary sequences a and b: both strictly
increasing, together they cover the positive integers once, b(0) = 1, and a(n) = b(n) + b(2n). It says

  Empirically,
  (1) {a(n) - 4*n: n >= 0} = {2,3} and {3*b(n) - 4*n: n >= 0} = {2,3,4,5}.
  (2) If the equation for a(n) is generalized to a(n) = b(h*n) + b(k*n), where 1 <= h < k, then
      {a(n) - (h + k + 1)*n: n >= 0} = {2,3} and
      {(h + k)*b(n) - (h + k + 1)*n : n >= 0} = {k + h - 1, k + h, ..., 2*k + 2*h - 1}.
  (3) {a(n) - a(n-1): n >= 1} = {h+k, h+k+1, h+k+2}.
  (4) {k*b(n)-b(k*n): n >= 0} = {k-2, k-1, ..., 2*k-2}

Here, for every 1 ≤ h < k and any a, b obeying those rules (s = h + k):
* `kimberling_a`: a(n) - (s+1)n is 2 or 3, and both occur (n = 0 and n = 1);
* `kimberling_b`: s·b(m) - (s+1)m lies in [s - 1, 2s - 1], and every value there occurs;
* `kimberling_diff`: a(n+1) - a(n) lies in [s, s + 2];
* `kimberling_kb`: k·b(n) - b(kn) lies in [k - 2, 2k - 2].
For (3) and (4) Lean proves the inclusion only; that every value occurs is checked by `check.py`.
`example_24` builds the solution for h = 2, k = 4 (Kimberling and Moses, Theorem 3), so the hypotheses
can be met.
-/
import Mathlib.Tactic

namespace A304799

open Finset

/-- The rules of the entry, for parameters h and k. -/
structure Rules (h k : ℕ) (a b : ℕ → ℕ) : Prop where
  a_mono : StrictMono a
  b_mono : StrictMono b
  cover : ∀ x, 1 ≤ x → (∃ n, a n = x) ∨ (∃ m, b m = x)
  disjoint : ∀ n m, a n ≠ b m
  b0 : b 0 = 1
  eq : ∀ n, a n = b (h * n) + b (k * n)

variable {h k : ℕ} {a b : ℕ → ℕ}

lemma b_pos (R : Rules h k a b) (m : ℕ) : 1 ≤ b m := by
  have := R.b_mono.monotone (Nat.zero_le m); rw [R.b0] at this; exact this

lemma a_zero (R : Rules h k a b) : a 0 = 2 := by
  rw [R.eq]; simp [R.b0]

lemma a_pos (R : Rules h k a b) (n : ℕ) : 1 ≤ a n := by
  have := R.a_mono.monotone (Nat.zero_le n); rw [a_zero R] at this; omega

/-- Counting: if exactly the a's with index below t and the b's with index below u are at most y,
then y = t + u. -/
lemma count (R : Rules h k a b) (y t u : ℕ) (ha : ∀ j, a j ≤ y ↔ j < t)
    (hb : ∀ i, b i ≤ y ↔ i < u) : y = t + u := by
  have hset : Icc 1 y = (range t).image a ∪ (range u).image b := by
    ext x
    simp only [mem_Icc, mem_union, mem_image, mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      rcases R.cover x h1 with ⟨n, rfl⟩ | ⟨m, rfl⟩
      · exact Or.inl ⟨n, (ha n).1 h2, rfl⟩
      · exact Or.inr ⟨m, (hb m).1 h2, rfl⟩
    · rintro (⟨n, hn, rfl⟩ | ⟨m, hm, rfl⟩)
      · exact ⟨a_pos R n, (ha n).2 hn⟩
      · exact ⟨b_pos R m, (hb m).2 hm⟩
  have hdis : Disjoint ((range t).image a) ((range u).image b) := by
    rw [Finset.disjoint_left]
    simp only [mem_image, mem_range]
    rintro x ⟨n, -, rfl⟩ ⟨m, -, hm⟩
    exact R.disjoint n m hm.symm
  have := congrArg Finset.card hset
  rw [card_union_of_disjoint hdis, card_image_of_injective _ R.a_mono.injective,
    card_image_of_injective _ R.b_mono.injective, card_range, card_range, Nat.card_Icc] at this
  omega

/-- The b's below a(n), bounded by the a's below them: if the bounds on a hold below n and
m ≤ k·n, then (s+1)m + s ≤ s·b(m) + 1 ≤ (s+1)m + 2s. -/
lemma b_bounds (R : Rules h k a b) (hh : 1 ≤ h) (n : ℕ)
    (IH : ∀ j < n, (h + k + 1) * j + 2 ≤ a j ∧ a j ≤ (h + k + 1) * j + 3)
    (m : ℕ) (hm : m ≤ k * n) :
    (h + k + 1) * m + (h + k) ≤ (h + k) * b m + 1 ∧
      (h + k) * b m + 1 ≤ (h + k + 1) * m + 2 * (h + k) := by
  -- b m < a n
  have hlt : b m < a n := by
    rw [R.eq n]
    have := R.b_mono.monotone hm
    have := b_pos R (h * n)
    omega
  have hex : ∃ j, b m < a j := ⟨n, hlt⟩
  classical
  set t := Nat.find hex with ht
  have htn : t ≤ n := Nat.find_min' hex hlt
  have hat : b m < a t := Nat.find_spec hex
  have ha : ∀ j, a j ≤ b m ↔ j < t := by
    intro j
    constructor
    · intro hj
      by_contra hc
      push Not at hc
      have := R.a_mono.monotone hc
      omega
    · intro hj
      have := Nat.find_min hex hj
      omega
  have hb : ∀ i, b i ≤ b m ↔ i < m + 1 := by
    intro i; rw [R.b_mono.le_iff_le]; omega
  have hy := count R (b m) t (m + 1) ha hb
  constructor
  · -- lower bound
    rcases Nat.lt_or_ge t n with htn' | htn'
    · have h1 := (IH t htn').2
      -- b m < a t ≤ (s+1) t + 3, and b m = t + m + 1
      have h2 : m ≤ (h + k) * t + 1 := by nlinarith
      rw [hy]; nlinarith
    · have ht' : t = n := le_antisymm htn htn'
      rw [ht'] at hy
      have h2 : m ≤ (h + k) * n := by nlinarith
      rw [hy]; nlinarith
  · -- upper bound
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · rw [h0] at hy; rw [hy]; nlinarith
    · obtain ⟨t', ht'⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      have h1 := (IH t' (by omega)).1
      have h2 : a t' ≤ b m := (ha t').2 (by omega)
      have h3 : a t' ≠ b m := R.disjoint t' m
      have h4 : a t' < b m := lt_of_le_of_ne h2 h3
      rw [ht'] at hy
      have h5 : (h + k) * t' + 1 ≤ m := by nlinarith
      rw [hy]; nlinarith

/-- Claim (2), first half: a(n) - (h+k+1)n is 2 or 3. -/
theorem a_bounds (R : Rules h k a b) (hh : 1 ≤ h) (hk : h < k) (n : ℕ) :
    (h + k + 1) * n + 2 ≤ a n ∧ a n ≤ (h + k + 1) * n + 3 := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    have B1 := b_bounds R hh n IH (h * n) (Nat.mul_le_mul_right n hk.le)
    have B2 := b_bounds R hh n IH (k * n) le_rfl
    have he : (h + k) * a n = (h + k) * b (h * n) + (h + k) * b (k * n) := by rw [R.eq n]; ring
    -- s·a(n) = s·b(hn) + s·b(kn), with s ≥ 3
    have hs : 3 ≤ h + k := by omega
    constructor
    · by_contra hc
      push Not at hc
      have : (h + k) * a n + 2 ≤ (h + k) * ((h + k + 1) * n + 2) := by
        have : a n + 1 ≤ (h + k + 1) * n + 2 := hc
        nlinarith
      nlinarith
    · by_contra hc
      push Not at hc
      have : (h + k) * ((h + k + 1) * n + 4) ≤ (h + k) * a n := by
        have : (h + k + 1) * n + 4 ≤ a n := hc
        nlinarith
      nlinarith

/-- Claim (2), second half: (h+k+1)m + (h+k) - 1 ≤ (h+k)·b(m) ≤ (h+k+1)m + 2(h+k) - 1. -/
theorem b_window (R : Rules h k a b) (hh : 1 ≤ h) (hk : h < k) (m : ℕ) :
    (h + k + 1) * m + (h + k) ≤ (h + k) * b m + 1 ∧
      (h + k) * b m + 1 ≤ (h + k + 1) * m + 2 * (h + k) :=
  b_bounds R hh m (fun j _ => a_bounds R hh hk j) m (by nlinarith)

/-- For 1 ≤ m ≤ h + k + 1, b(m) = m + 2. -/
lemma b_small (R : Rules h k a b) (hh : 1 ≤ h) (hk : h < k) (m : ℕ) (h1 : 1 ≤ m)
    (h2 : m ≤ h + k + 1) : b m = m + 2 := by
  -- lower: b 1 ≥ 3, and b strictly increasing
  have hb1 : 3 ≤ b 1 := by
    have := R.b_mono (show 0 < 1 by norm_num)
    rw [R.b0] at this
    have hne : b 1 ≠ 2 := fun he => R.disjoint 0 1 (by rw [a_zero R, he])
    omega
  have hlow : ∀ i, b (i + 1) ≥ i + 3 := by
    intro i
    induction i with
    | zero => simpa using hb1
    | succ i ih => have := R.b_mono (show i + 1 < i + 1 + 1 by omega); omega
  have hl := hlow (m - 1)
  rw [show m - 1 + 1 = m by omega] at hl
  have W := (b_window R hh hk m).2
  rcases Nat.lt_or_ge m (h + k + 1) with hm | hm
  · -- s·b ≤ (s+1)m + 2s - 1 < s(m + 3)
    by_contra hc
    have : m + 3 ≤ b m := by omega
    nlinarith
  · have hm' : m = h + k + 1 := le_antisymm h2 hm
    subst hm'
    have hle : b (h + k + 1) ≤ h + k + 4 := by
      by_contra hc
      push Not at hc
      nlinarith
    -- a 1 = b h + b k = (h + 2) + (k + 2) = h + k + 4
    have hbh : b h = h + 2 := by
      have := b_window R hh hk h
      have hl' := hlow (h - 1)
      rw [show h - 1 + 1 = h by omega] at hl'
      by_contra hc
      have : h + 3 ≤ b h := by omega
      nlinarith
    have hbk : b k = k + 2 := by
      have := b_window R hh hk k
      have hl' := hlow (k - 1)
      rw [show k - 1 + 1 = k by omega] at hl'
      by_contra hc
      have : k + 3 ≤ b k := by omega
      nlinarith
    have ha1 : a 1 = h + k + 4 := by rw [R.eq 1]; simp [hbh, hbk]; ring
    have hne : b (h + k + 1) ≠ h + k + 4 := fun he => R.disjoint 1 _ (by rw [ha1, he])
    omega

lemma a_one (R : Rules h k a b) (hh : 1 ≤ h) (hk : h < k) : a 1 = (h + k + 1) * 1 + 3 := by
  rw [R.eq 1, mul_one, mul_one, b_small R hh hk h hh (by omega),
    b_small R hh hk k (by omega) (by omega)]
  ring

/-- Claim (2) in full: the set of values of a(n) - (h+k+1)n is exactly {2, 3}. -/
theorem kimberling_a (R : Rules h k a b) (hh : 1 ≤ h) (hk : h < k) :
    (∀ n, a n = (h + k + 1) * n + 2 ∨ a n = (h + k + 1) * n + 3) ∧
      a 0 = (h + k + 1) * 0 + 2 ∧ a 1 = (h + k + 1) * 1 + 3 := by
  refine ⟨fun n => ?_, by simp [a_zero R], a_one R hh hk⟩
  have := a_bounds R hh hk n
  omega

/-- Claim (2) for b in full: (h+k)·b(m) - (h+k+1)m takes exactly the values h+k-1, ..., 2(h+k)-1. -/
theorem kimberling_b (R : Rules h k a b) (hh : 1 ≤ h) (hk : h < k) :
    (∀ m, ∃ v, h + k - 1 ≤ v ∧ v ≤ 2 * (h + k) - 1 ∧ (h + k) * b m = (h + k + 1) * m + v) ∧
      (∀ v, h + k - 1 ≤ v → v ≤ 2 * (h + k) - 1 → ∃ m, (h + k) * b m = (h + k + 1) * m + v) := by
  constructor
  · intro m
    have W := b_window R hh hk m
    refine ⟨(h + k) * b m - (h + k + 1) * m, ?_, ?_, ?_⟩ <;> omega
  · intro v hv1 hv2
    refine ⟨2 * (h + k) - v, ?_⟩
    rw [b_small R hh hk _ (by omega) (by omega)]
    obtain ⟨w, rfl⟩ : ∃ w, v = h + k - 1 + w := ⟨v - (h + k - 1), by omega⟩
    obtain ⟨s, hs⟩ : ∃ s, s = h + k := ⟨_, rfl⟩
    rw [← hs] at hv2 ⊢
    have : 3 ≤ s := by omega
    obtain ⟨r, rfl⟩ : ∃ r, s = r + 3 := ⟨s - 3, by omega⟩
    have hw : w ≤ r + 3 := by omega
    obtain ⟨u, hu⟩ : ∃ u, u + w = r + 3 := ⟨r + 3 - w, by omega⟩
    rw [show 2 * (r + 3) - (r + 3 - 1 + w) = u + 1 by omega,
      show r + 3 - 1 + w = r + 2 + w by omega]
    nlinarith

/-- Claim (3), inclusion: a(n+1) - a(n) is h+k, h+k+1 or h+k+2. -/
theorem kimberling_diff (R : Rules h k a b) (hh : 1 ≤ h) (hk : h < k) (n : ℕ) :
    h + k ≤ a (n + 1) - a n ∧ a (n + 1) - a n ≤ h + k + 2 := by
  have h1 := a_bounds R hh hk n
  have h2 := a_bounds R hh hk (n + 1)
  rw [mul_add, mul_one] at h2
  omega

/-- Claim (4), inclusion: k·b(n) - b(kn) lies between k - 2 and 2k - 2. -/
theorem kimberling_kb (R : Rules h k a b) (hh : 1 ≤ h) (hk : h < k) (n : ℕ) :
    (k : ℤ) - 2 ≤ k * b n - b (k * n) ∧ (k : ℤ) * b n - b (k * n) ≤ 2 * k - 2 := by
  have W1 := b_window R hh hk n
  have W2 := b_window R hh hk (k * n)
  zify at W1 W2
  obtain ⟨X, hX⟩ : ∃ X : ℤ, X = k * b n - b (k * n) := ⟨_, rfl⟩
  rw [← hX]
  have hs : (h : ℤ) + k ≥ 3 := by omega
  have hkl : (k : ℤ) - 1 < h + k := by omega
  have hb : ((h : ℤ) + k) * X = k * ((h + k) * b n) - (h + k) * b (k * n) := by rw [hX]; ring
  constructor
  · by_contra hc
    push Not at hc
    have : X ≤ k - 3 := by omega
    have : ((h : ℤ) + k) * X ≤ (h + k) * (k - 3) := by nlinarith
    nlinarith
  · by_contra hc
    push Not at hc
    have : X ≥ 2 * k - 1 := by omega
    have : ((h : ℤ) + k) * X ≥ (h + k) * (2 * k - 1) := by nlinarith
    nlinarith

/-! ## A solution exists: h = 2, k = 4 (Kimberling and Moses 2021, Theorem 3) -/

/-- r(m) from Kimberling and Moses, Lemma 2. -/
def r24 (m : ℕ) : ℕ := if m = 0 then 1 else if m ≤ 7 then m + 2 else if m ≤ 13 then m + 3 else m + 4

def b24 (n : ℕ) : ℕ := 21 * (n / 18) + r24 (n % 18)

def c24 (m : ℕ) : ℕ := if m = 0 then 2 else if m = 1 then 10 else 17

def a24 (n : ℕ) : ℕ := 21 * (n / 3) + c24 (n % 3)

lemma b24_succ (n : ℕ) : b24 n < b24 (n + 1) := by
  obtain ⟨q, c, hc, rfl⟩ : ∃ q c, c < 18 ∧ n = 18 * q + c :=
    ⟨n / 18, n % 18, Nat.mod_lt _ (by norm_num), by omega⟩
  unfold b24
  rcases Nat.lt_or_ge c 17 with h | h
  · rw [show (18 * q + c) / 18 = q by omega, show (18 * q + c) % 18 = c by omega,
      show (18 * q + c + 1) / 18 = q by omega, show (18 * q + c + 1) % 18 = c + 1 by omega]
    interval_cases c <;> simp [r24]
  · rw [show (18 * q + c) / 18 = q by omega, show (18 * q + c) % 18 = c by omega,
      show (18 * q + c + 1) / 18 = q + 1 by omega, show (18 * q + c + 1) % 18 = 0 by omega]
    interval_cases c; simp [r24]; omega

lemma a24_succ (n : ℕ) : a24 n < a24 (n + 1) := by
  obtain ⟨q, c, hc, rfl⟩ : ∃ q c, c < 3 ∧ n = 3 * q + c :=
    ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  unfold a24
  rcases Nat.lt_or_ge c 2 with h | h
  · rw [show (3 * q + c) / 3 = q by omega, show (3 * q + c) % 3 = c by omega,
      show (3 * q + c + 1) / 3 = q by omega, show (3 * q + c + 1) % 3 = c + 1 by omega]
    interval_cases c <;> simp [c24]
  · rw [show (3 * q + c) / 3 = q by omega, show (3 * q + c) % 3 = c by omega,
      show (3 * q + c + 1) / 3 = q + 1 by omega, show (3 * q + c + 1) % 3 = 0 by omega]
    interval_cases c; simp [c24]; omega

theorem example_24 : Rules 2 4 a24 b24 where
  a_mono := strictMono_nat_of_lt_succ a24_succ
  b_mono := strictMono_nat_of_lt_succ b24_succ
  cover := by
    intro x hx
    -- x = 21 q + c; c ∈ {2, 10, 17} is an a, anything else a b
    obtain ⟨q, c, hc, rfl⟩ : ∃ q c, c < 21 ∧ x = 21 * q + c := ⟨x / 21, x % 21, Nat.mod_lt _ (by norm_num), by omega⟩
    by_cases ha : c = 2 ∨ c = 10 ∨ c = 17
    · left
      rcases ha with rfl | rfl | rfl
      · exact ⟨3 * q, by unfold a24 c24; simp⟩
      · exact ⟨3 * q + 1, by unfold a24 c24; simp; omega⟩
      · exact ⟨3 * q + 2, by unfold a24 c24; simp; omega⟩
    · right
      push Not at ha
      -- position of c among the residues of b
      rcases Nat.eq_zero_or_pos c with h0 | hpos
      · subst h0
        obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        exact ⟨18 * q' + 17, by unfold b24 r24; simp; omega⟩
      · refine ⟨18 * q + (if c = 1 then 0 else if c ≤ 9 then c - 2 else if c ≤ 16 then c - 3 else c - 4), ?_⟩
        unfold b24 r24
        split_ifs <;> simp_all <;> omega
  disjoint := by
    intro n m he
    unfold a24 b24 c24 r24 at he
    have := Nat.mod_lt m (show 18 > 0 by norm_num)
    have := Nat.mod_lt n (show 3 > 0 by norm_num)
    split_ifs at he <;> omega
  b0 := by decide
  eq := by
    intro n
    obtain ⟨q, c, hc, rfl⟩ : ∃ q c, c < 9 ∧ n = 9 * q + c := ⟨n / 9, n % 9, Nat.mod_lt _ (by norm_num), by omega⟩
    have e1 : a24 (9 * q + c) = 63 * q + a24 c := by
      unfold a24
      rw [show (9 * q + c) / 3 = 3 * q + c / 3 by omega, show (9 * q + c) % 3 = c % 3 by omega]
      ring
    have e2 : b24 (2 * (9 * q + c)) = 21 * q + b24 (2 * c) := by
      unfold b24
      rw [show 2 * (9 * q + c) / 18 = q + 2 * c / 18 by omega,
        show 2 * (9 * q + c) % 18 = 2 * c % 18 by omega]
      ring
    have e3 : b24 (4 * (9 * q + c)) = 42 * q + b24 (4 * c) := by
      unfold b24
      rw [show 4 * (9 * q + c) / 18 = 2 * q + 4 * c / 18 by omega,
        show 4 * (9 * q + c) % 18 = 4 * c % 18 by omega]
      ring
    rw [e1, e2, e3]
    interval_cases c <;> simp [a24, b24, c24, r24] <;> omega

/-- The theorems apply: for h = 2, k = 4 the solution has a(n) - 7n ∈ {2, 3}. -/
example (n : ℕ) : a24 n = 7 * n + 2 ∨ a24 n = 7 * n + 3 :=
  (kimberling_a example_24 (by norm_num) (by norm_num)).1 n

end A304799
