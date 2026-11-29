/-
A306598: the circulant determinant of the divisors of n.

The OEIS entry A306598 (Rémy Sigrist, 2019) is

  Determinant of the circulant matrix whose first column corresponds to the divisors of n.

and carries the formula

  Apparently, a(n) > 0 iff n is a square.

For n = 12 the entry's example shows the matrix with first column 1, 2, 3, 4, 6, 12 and entry (i, j) equal to the
divisor in place (i - j) mod 6. That is Mathlib's `Matrix.circulant v`, with `circulant v i j = v (i - j)`.

The proof: over ℂ the circulant is diagonalized by the Vandermonde matrix of the m-th roots of unity, so its
determinant is ∏ f(ω^j), where f is the polynomial of the first column. The factors at ω^j and ω^(-j) are
conjugate, f(1) > 0, and f(-1) < 0 for even m because the divisors increase. No factor vanishes: for an increasing
positive sequence, (1 - z) f(z) = 0 with z^m = 1 forces z = 1 (the Eneström–Kakeya argument, taken on real parts).
So the determinant has the sign of f(-1)^[m even], positive exactly when the number of divisors is odd, which is
when n is a square.
-/
import Mathlib

open Matrix Finset Complex

namespace A306598

/-! ### The determinant as a product over roots of unity -/

lemma pow_mod_eq {z : ℂ} {m : ℕ} (hz : z ^ m = 1) (a : ℕ) : z ^ a = z ^ (a % m) := by
  conv_lhs => rw [← Nat.mod_add_div a m, pow_add, pow_mul, hz, one_pow, mul_one]

/-- The polynomial whose coefficients are the first column. -/
noncomputable def f {m : ℕ} (v : Fin m → ℂ) (z : ℂ) : ℂ := ∑ i : Fin m, v i * z ^ (i : ℕ)

lemma eigen {m : ℕ} [NeZero m] (v : Fin m → ℂ) {z : ℂ} (hz : z ^ m = 1) (k : Fin m) :
    ∑ i : Fin m, z ^ (i : ℕ) * v (i - k) = f v z * z ^ (k : ℕ) := by
  rw [f, Finset.sum_mul, ← Equiv.sum_comp (Equiv.addRight k)]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, Fin.val_add]
  rw [← pow_mod_eq hz, pow_add]
  ring

lemma vandermonde_mul_circulant {m : ℕ} [NeZero m] (v w : Fin m → ℂ) (hw : ∀ j, w j ^ m = 1) :
    vandermonde w * circulant v = diagonal (fun j => f v (w j)) * vandermonde w := by
  refine Matrix.ext fun j k => ?_
  rw [diagonal_mul, Matrix.mul_apply]
  simp only [vandermonde_apply, circulant_apply]
  exact eigen v (hw j) k

theorem det_circulant {m : ℕ} [NeZero m] (v : Fin m → ℂ) {ω : ℂ} (hω : IsPrimitiveRoot ω m) :
    (circulant v).det = ∏ j : Fin m, f v (ω ^ (j : ℕ)) := by
  set w : Fin m → ℂ := fun j => ω ^ (j : ℕ) with hwdef
  have hw : ∀ j, w j ^ m = 1 := fun j => by
    simp only [w]; rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  have hinj : Function.Injective w := fun a b h => Fin.ext (hω.pow_inj a.isLt b.isLt h)
  have hV := det_vandermonde_ne_zero_iff.mpr hinj
  have h := congrArg det (vandermonde_mul_circulant v w hw)
  rw [det_mul, det_mul, det_diagonal] at h
  exact mul_left_cancel₀ hV (h.trans (mul_comm _ _))

/-! ### Real coefficients: conjugate factors -/

lemma conj_root {m : ℕ} [NeZero m] {ω : ℂ} (hω : IsPrimitiveRoot ω m) (j : Fin m) :
    (starRingEnd ℂ) (ω ^ (j : ℕ)) = ω ^ ((-j : Fin m) : ℕ) := by
  have hn : ‖ω ^ (j : ℕ)‖ = 1 := by rw [norm_pow, hω.norm'_eq_one (NeZero.ne m), one_pow]
  have h1 : ω ^ ((-j : Fin m) : ℕ) * ω ^ (j : ℕ) = 1 := by
    rw [← pow_add, pow_mod_eq hω.pow_eq_one, ← Fin.val_add, neg_add_cancel]
    simp
  have hc : (starRingEnd ℂ) (ω ^ (j : ℕ)) * ω ^ (j : ℕ) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
  have hne : ω ^ (j : ℕ) ≠ 0 := by
    intro h; rw [h, norm_zero] at hn; norm_num at hn
  exact mul_right_cancel₀ hne (hc.trans h1.symm)

lemma f_conj {m : ℕ} (d : ℕ → ℝ) (z : ℂ) :
    f (fun i : Fin m => (d i : ℂ)) ((starRingEnd ℂ) z)
      = (starRingEnd ℂ) (f (fun i : Fin m => (d i : ℂ)) z) := by
  simp [f, map_sum, map_mul, map_pow, Complex.conj_ofReal]

lemma f_range {m : ℕ} (d : ℕ → ℝ) (z : ℂ) :
    f (fun i : Fin m => (d i : ℂ)) z = ∑ i ∈ range m, (d i : ℂ) * z ^ i :=
  Fin.sum_univ_eq_sum_range (fun i => (d i : ℂ) * z ^ i) m

/-! ### No factor vanishes (Eneström–Kakeya on the roots of unity) -/

lemma tele (d : ℕ → ℂ) (z : ℂ) (M : ℕ) :
    (1 - z) * ∑ i ∈ range (M + 1), d i * z ^ i
      = d 0 + ∑ i ∈ range M, (d (i + 1) - d i) * z ^ (i + 1) - d M * z ^ (M + 1) := by
  induction M with
  | zero => simp; ring
  | succ M ih => rw [sum_range_succ, mul_add, ih, sum_range_succ]; ring

lemma ne_zero_of_root (d : ℕ → ℝ) (m : ℕ) (hm : 2 ≤ m) (hinc' : ∀ i, i + 1 < m → d i < d (i + 1))
    {z : ℂ} (hz : z ^ m = 1) (hz1 : z ≠ 1) :
    ∑ i ∈ range m, (d i : ℂ) * z ^ i ≠ 0 := by
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
  have hM : 1 ≤ M := by omega
  have hinc : ∀ i < M, d i < d (i + 1) := fun i hi => hinc' i (by omega)
  intro h0
  have ht := tele (fun i => (d i : ℂ)) z M
  rw [h0, mul_zero, hz, mul_one] at ht
  have hsum : ∑ i ∈ range M, (d (i + 1) - d i) = d M - d 0 := sum_range_sub d M
  have hnorm : ‖z‖ = 1 := by
    have h := congrArg norm hz
    rw [norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).mp h
  have hre : ∑ i ∈ range M, (d (i + 1) - d i) * (1 - (z ^ (i + 1)).re) = 0 := by
    have h := congrArg Complex.re ht
    simp only [zero_re, add_re, sub_re, ofReal_re, re_sum, mul_re, ofReal_im, sub_im,
      sub_self, zero_mul, sub_zero] at h
    simp only [mul_sub, mul_one, sum_sub_distrib, hsum]
    linarith
  have hnn : ∀ i ∈ range M, 0 ≤ (d (i + 1) - d i) * (1 - (z ^ (i + 1)).re) := fun i hi => by
    have h1 : (z ^ (i + 1)).re ≤ 1 :=
      calc (z ^ (i + 1)).re ≤ ‖z ^ (i + 1)‖ := re_le_norm _
        _ = 1 := by rw [norm_pow, hnorm, one_pow]
    have h2 := hinc i (mem_range.mp hi)
    nlinarith
  have h0' := (sum_eq_zero_iff_of_nonneg hnn).mp hre 0 (mem_range.mpr (by omega))
  have hc := hinc 0 (by omega)
  simp only [zero_add, pow_one] at h0'
  have hre1 : z.re = 1 := by
    rcases mul_eq_zero.mp h0' with h | h
    · linarith
    · linarith
  apply hz1
  have him : z.im = 0 := by
    have hn := Complex.sq_norm z
    rw [hnorm, normSq_apply, hre1] at hn
    nlinarith
  exact Complex.ext (by simp [hre1]) (by simp [him])

/-! ### f(1) > 0 and f(-1) < 0 -/

lemma alt_eq (d : ℕ → ℝ) (K : ℕ) :
    ∑ i ∈ range (2 * K), d i * (-1) ^ i = ∑ k ∈ range K, (d (2 * k) - d (2 * k + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, pow_succ, (by simp [pow_mul] : ((-1 : ℝ)) ^ (2 * K) = 1)]
    ring

lemma alt_neg (d : ℕ → ℝ) (K : ℕ) (hK : 1 ≤ K) (hinc : ∀ i, i + 1 < 2 * K → d i < d (i + 1)) :
    ∑ i ∈ range (2 * K), d i * (-1) ^ i < 0 := by
  rw [alt_eq]
  apply sum_neg
  · intro k hk
    have := hinc (2 * k) (by have := mem_range.mp hk; omega)
    linarith
  · exact ⟨0, mem_range.mpr (by omega)⟩

/-! ### The sign of the determinant -/

/-- For an increasing positive first column of length m, the circulant determinant is a nonzero real
number, positive exactly when m is odd. -/
theorem sign_det (m : ℕ) [NeZero m] (d : ℕ → ℝ) (hpos : ∀ i < m, 0 < d i)
    (hinc : ∀ i, i + 1 < m → d i < d (i + 1)) :
    ∃ r : ℝ, (circulant (fun i : Fin m => (d i : ℂ))).det = r ∧ r ≠ 0 ∧ (0 < r ↔ Odd m) := by
  have hm : m ≠ 0 := NeZero.ne m
  set ω : ℂ := exp (2 * Real.pi * I / m)
  have hω : IsPrimitiveRoot ω m := Complex.isPrimitiveRoot_exp m hm
  set v : Fin m → ℂ := fun i => (d i : ℂ)
  set g : Fin m → ℂ := fun j => f v (ω ^ (j : ℕ)) with hg
  rw [det_circulant v hω]
  -- the four kinds of index: 0, the lower half, the middle, the upper half
  set A : Fin m → ℂ := fun j => if (j : ℕ) = 0 then g j else 1
  set B : Fin m → ℂ := fun j => if 0 < (j : ℕ) ∧ 2 * (j : ℕ) < m then g j else 1
  set C : Fin m → ℂ := fun j => if 2 * (j : ℕ) = m then g j else 1
  set E : Fin m → ℂ := fun j => if m < 2 * (j : ℕ) then g j else 1
  have hsplit : ∀ j, g j = A j * B j * C j * E j := fun j => by
    simp only [A, B, C, E]
    split_ifs <;> (try simp) <;> omega
  have hprod : ∏ j, g j = (∏ j, A j) * (∏ j, B j) * (∏ j, C j) * (∏ j, E j) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun j _ => hsplit j
  rw [show (∏ j : Fin m, f v (ω ^ (j : ℕ))) = ∏ j, g j from rfl, hprod]
  -- f(1)
  have hA : ∏ j, A j = ((∑ i ∈ range m, d i : ℝ) : ℂ) := by
    rw [Fintype.prod_eq_single 0 (fun j hj => by
      simp only [A]; rw [ite_eq_right]; intro h; exact hj (Fin.ext (by simpa using h)))]
    simp [A, g, f_range, v]
  -- the upper half is the conjugate of the lower half
  have hneg : ∀ j : Fin m, 0 < (j : ℕ) → ((-j : Fin m) : ℕ) = m - j := fun j hj => by
    rw [Fin.val_neg']; exact Nat.mod_eq_of_lt (by omega)
  have hE : ∏ j, E j = (starRingEnd ℂ) (∏ j, B j) := by
    rw [map_prod, ← Equiv.prod_comp (Equiv.neg (Fin m))]
    refine prod_congr rfl fun j _ => ?_
    simp only [Equiv.neg_apply, E, B]
    by_cases h0 : (j : ℕ) = 0
    · have : (-j : Fin m) = 0 := by rw [show j = 0 from Fin.ext (by simpa using h0), neg_zero]
      rw [this]; simp [h0]
    · have hj := Nat.pos_of_ne_zero h0
      rw [hneg j hj]
      by_cases hc : 2 * (j : ℕ) < m
      · rw [ite_eq_left (by omega), ite_eq_left ⟨hj, hc⟩]
        simp only [g, ← conj_root hω, v]
        exact f_conj d _
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), map_one]
  -- the lower half is nonzero
  have hg0 : ∀ j : Fin m, 0 < (j : ℕ) → g j ≠ 0 := fun j hj => by
    simp only [g, v, f_range]
    have hz : (ω ^ (j : ℕ)) ^ m = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
    have hz1 : ω ^ (j : ℕ) ≠ 1 := hω.pow_ne_one_of_pos_of_lt (by omega) j.isLt
    exact ne_zero_of_root d m (by have := j.isLt; omega) hinc hz hz1
  have hB : ∏ j, B j ≠ 0 := by
    rw [prod_ne_zero_iff]
    intro j _
    simp only [B]
    split_ifs with h
    · exact hg0 j h.1
    · exact one_ne_zero
  have hBE : (∏ j, B j) * (∏ j, E j) = ((normSq (∏ j, B j) : ℝ) : ℂ) := by
    rw [hE, Complex.mul_conj]
  have hNpos : 0 < normSq (∏ j, B j) := normSq_pos.mpr hB
  -- the middle: empty for odd m, the factor f(-1) for even m
  rcases Nat.even_or_odd m with ⟨K, hK⟩ | hodd
  · have hK' : m = 2 * K := by omega
    have hKpos : 1 ≤ K := by omega
    have hC : ∏ j, C j = ((∑ i ∈ range m, d i * (-1) ^ i : ℝ) : ℂ) := by
      have hKlt : K < m := by omega
      rw [Fintype.prod_eq_single ⟨K, hKlt⟩ (fun j hj => by
        simp only [C]; rw [ite_eq_right]; intro h; exact hj (Fin.ext (by simp; omega)))]
      have hmid : ω ^ K = -1 := by
        have h2 : ω ^ K * ω ^ K = 1 := by rw [← pow_add, show K + K = m by omega, hω.pow_eq_one]
        rcases mul_self_eq_one_iff.mp h2 with h | h
        · exact absurd h (hω.pow_ne_one_of_pos_of_lt (by omega) hKlt)
        · exact h
      simp only [C, g, v, f_range, show 2 * K = m by omega, ite_true, hmid]
      push_cast; rfl
    have hneg1 : ∑ i ∈ range m, d i * (-1) ^ i < 0 := by
      rw [hK']; exact alt_neg d K hKpos (fun i hi => hinc i (by omega))
    have hS : 0 < ∑ i ∈ range m, d i :=
      sum_pos (fun i hi => hpos i (mem_range.mp hi)) ⟨0, mem_range.mpr (by omega)⟩
    refine ⟨(∑ i ∈ range m, d i) * (∑ i ∈ range m, d i * (-1) ^ i) * normSq (∏ j, B j),
      ?_, ?_, ?_⟩
    · have hr : ∀ a b c e : ℂ, a * b * c * e = a * c * (b * e) := fun a b c e => by ring
      rw [hA, hC, hr, hBE]; push_cast; ring
    · have := mul_neg_of_pos_of_neg hS hneg1
      exact (mul_neg_of_neg_of_pos this hNpos).ne
    · constructor
      · intro h
        have := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hS hneg1) hNpos
        linarith
      · intro h; exact absurd h (Nat.not_odd_iff_even.mpr ⟨K, hK⟩)
  · have hC : ∏ j, C j = 1 := by
      apply prod_eq_one; intro j _
      simp only [C]; rw [ite_eq_right]; obtain ⟨t, ht⟩ := hodd; omega
    have hS : 0 < ∑ i ∈ range m, d i :=
      sum_pos (fun i hi => hpos i (mem_range.mp hi)) ⟨0, mem_range.mpr (by omega)⟩
    refine ⟨(∑ i ∈ range m, d i) * normSq (∏ j, B j), ?_, (mul_pos hS hNpos).ne', ?_⟩
    · rw [hA, hC, mul_one, mul_assoc, hBE]; push_cast; ring
    · exact ⟨fun _ => hodd, fun _ => mul_pos hS hNpos⟩

/-! ### The number of divisors is odd exactly for squares -/

lemma card_divisors_odd_iff {n : ℕ} (hn : n ≠ 0) : Odd #n.divisors ↔ IsSquare n := by
  classical
  have h1 := card_filter_add_card_filter_not (s := n.divisors) (fun d => d * d < n)
  have h2 := card_filter_add_card_filter_not
    (s := n.divisors.filter (fun d => ¬ d * d < n)) (fun d => d * d = n)
  rw [filter_filter, filter_filter] at h2
  have hAC : #(n.divisors.filter (fun d => d * d < n))
      = #(n.divisors.filter (fun d => ¬ d * d < n ∧ ¬ d * d = n)) := by
    apply card_bij' (fun d _ => n / d) (fun d _ => n / d)
    · intro d hd
      simp only [mem_filter, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨⟨e, he⟩, -⟩, hlt⟩ := hd
      have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at he; exact hn he)
      have : n / d = e := by rw [he, Nat.mul_div_cancel_left e hd0]
      rw [this]
      refine ⟨⟨⟨d, by rw [he, mul_comm]⟩, hn⟩, ?_, ?_⟩ <;> subst he <;> intro h <;> nlinarith
    · intro d hd
      simp only [mem_filter, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨⟨e, he⟩, -⟩, hge, hne⟩ := hd
      have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at he; exact hn he)
      have : n / d = e := by rw [he, Nat.mul_div_cancel_left e hd0]
      rw [this]
      refine ⟨⟨⟨d, by rw [he, mul_comm]⟩, hn⟩, ?_⟩
      subst he
      have : d * d ≠ d * e := hne
      have hde : e < d := by
        by_contra h'; push Not at h'
        rcases Nat.eq_or_lt_of_le h' with h'' | h''
        · exact this (by rw [h''])
        · exact hge (Nat.mul_lt_mul_of_pos_left h'' hd0)
      have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      exact Nat.mul_lt_mul_of_pos_right hde he0
    · intro d hd
      simp only [mem_filter, Nat.mem_divisors] at hd
      exact Nat.div_div_self hd.1.1 hn
    · intro d hd
      simp only [mem_filter, Nat.mem_divisors] at hd
      exact Nat.div_div_self hd.1.1 hn
  have hB : #(n.divisors.filter (fun d => ¬ d * d < n ∧ d * d = n)) = if IsSquare n then 1 else 0 := by
    split_ifs with hsq
    · obtain ⟨r, hr⟩ := hsq
      rw [card_eq_one]
      refine ⟨r, ?_⟩
      ext d
      simp only [mem_filter, Nat.mem_divisors, mem_singleton]
      constructor
      · rintro ⟨-, -, h⟩; exact Nat.mul_self_inj.mp (h.trans hr)
      · rintro rfl; exact ⟨⟨⟨d, hr⟩, hn⟩, by omega, hr.symm⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro d _ h; exact hsq ⟨d, h.2.symm⟩
  rw [← h1, ← h2, ← hAC, hB]
  split_ifs with hsq
  · simp only [hsq, iff_true]; exact ⟨#(n.divisors.filter (fun d => d * d < n)), by ring⟩
  · simp only [hsq, iff_false, Nat.not_odd_iff_even]
    exact ⟨#(n.divisors.filter (fun d => d * d < n)), by omega⟩

/-! ### The entry -/

/-- **A306598.** The determinant of the circulant matrix whose first column is the divisors of n, in
increasing order, is never 0, and it is positive exactly when n is a square. -/
theorem a306598 (n : ℕ) (hn : 0 < n) :
    let D := (circulant (fun i : Fin #n.divisors =>
      ((n.divisors.orderEmbOfFin rfl i : ℕ) : ℤ))).det
    D ≠ 0 ∧ (0 < D ↔ IsSquare n) := by
  intro D
  set k := #n.divisors with hk
  have hkpos : 0 < k := card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩
  have : NeZero k := ⟨hkpos.ne'⟩
  set e := n.divisors.orderEmbOfFin (rfl : #n.divisors = k)
  set dR : ℕ → ℝ := fun i => if h : i < k then ((e ⟨i, h⟩ : ℕ) : ℝ) else 0
  have hpos : ∀ i < k, 0 < dR i := fun i hi => by
    simp only [dR, dite_eq_left hi]
    exact_mod_cast Nat.pos_of_mem_divisors (n.divisors.orderEmbOfFin_mem rfl ⟨i, hi⟩)
  have hinc : ∀ i, i + 1 < k → dR i < dR (i + 1) := fun i hi => by
    simp only [dR, dite_eq_left hi, dite_eq_left (show i < k by omega)]
    exact_mod_cast e.strictMono (Fin.mk_lt_mk.mpr (by omega))
  obtain ⟨r, hr, hr0, hrs⟩ := sign_det k dR hpos hinc
  have hcast : ((D : ℝ) : ℂ) = (r : ℂ) := by
    rw [← hr, Complex.ofReal_intCast]
    have := RingHom.map_det (Int.castRingHom ℂ) (circulant (fun i : Fin k =>
      ((n.divisors.orderEmbOfFin rfl i : ℕ) : ℤ)))
    simp only [eq_intCast] at this
    rw [this, RingHom.mapMatrix_apply, map_circulant]
    congr 1
    funext i
    simp [dR, e]
  have hDr : (D : ℝ) = r := Complex.ofReal_inj.mp hcast
  refine ⟨fun h => hr0 (by rw [← hDr, h]; simp), ?_⟩
  rw [← card_divisors_odd_iff hn.ne', ← hrs, ← hDr]
  exact Int.cast_pos.symm

end A306598
