/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FloorCFQuadraticOrders.RectDescent

import Mathlib.Tactic

/-!
# Classification of Infinite Rectangular Floor Continued Fractions (`d = 1, 2, 3`, `d = 4`, `d ≥ 5`)

Generated and checked by AI systems.

Combines Theorem 1 (`rect_eventually_constant_digit`) with the exact classification of the
constant-digit Möbius map `M_d(z) = 1 / (z + √(-d))`:
- **Elliptic (`d = 1, 2, 3`):** Every infinite orbit is eventually periodic with constant digit
  `-√(-d)` and minimal period `3` (`d = 1`), `4` (`d = 2`), or `6` (or the unique fixed point
  `(1 - √(-3)) / 2` for `d = 3`). Also establishes the standalone two-way `M_d` periodicity
  characterization excluding poles, and explicit infinite families of pairwise disjoint cycles
  (including the disjoint `d = 1` 3-cycles `3/4 - i/2` and `2/3 - i/2`).
- **Parabolic (`d = 4`):** Exact trichotomy: termination, eventual fixed point `-i = ⟨0, -1/2⟩`,
  or eventual entry into the forward-invariant half-strip `Re(u) ≥ 0, Im(u) < -1` (`u.s ≥ 0,
  u.t < -1/2`) with explicit non-repeating tail `z_{K+n} = -i + 1 / (u - n i)` converging to `-i`.
  Also verifies the linear-denominator witness `z = -i/2 = ⟨0, -1/4⟩`.
- **Hyperbolic (`d ≥ 5`):** No fixed point of `M_d` lies in `ℚ(√(-d))`; every infinite orbit
  has pairwise distinct tail iterates converging in `ℂ` to `z* = i (√(d - 4) - √d) / 2`.
  Also establishes the independent invariant trap strip `0 ≤ s < 1, -1/2 ≤ t < 0`.
-/

@[expose] public section

namespace FloorCFQuadraticOrders

/-! ## Shared Helpers: Injectivity, Constant-Tail Iteration, and Rational Non-Squares -/

lemma rectToComplex_inj {d : ℕ} (hd : 1 ≤ d) {z w : RectElem}
    (h : rectToComplex d z = rectToComplex d w) : z = w := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hd)
  have hsqrt : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [rectToComplex, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.ratCast_re, Complex.ratCast_im,
    Complex.add_im, Complex.mul_im, mul_zero, sub_zero, add_zero, mul_one, zero_mul, zero_add] at hre him
  have hs : z.s = w.s := by exact_mod_cast hre
  have ht_real : (z.t : ℝ) = (w.t : ℝ) := mul_right_cancel₀ hsqrt him
  have ht : z.t = w.t := by exact_mod_cast ht_real
  exact RectElem.ext hs ht

lemma rectToComplex_rectTailStep {d : ℕ} (hd : 1 ≤ d) {z : RectElem} (hz : z ≠ ⟨0, -1⟩) :
    rectToComplex d (rectTailStep d z) =
      (rectToComplex d z + (Real.sqrt (d : ℝ) : ℂ) * Complex.I)⁻¹ := by
  have hne : (⟨z.s, z.t + 1⟩ : RectElem) ≠ ⟨0, 0⟩ := by
    intro h
    have hs : z.s = 0 := congrArg RectElem.s h
    have ht : z.t + 1 = 0 := congrArg RectElem.t h
    exact hz (RectElem.ext hs (by linarith))
  unfold rectTailStep
  rw [rectToComplex_rectInv hd hne]
  congr 1
  simp only [rectToComplex, Rat.cast_add, Rat.cast_one]
  ring

lemma rectStep_eq_rectTailStep_of_floor {d : ℕ} {z : RectElem}
    (hfl : rectFloor z = (0, -1)) (hne : z ≠ ⟨0, -1⟩) :
    rectStep d z = some (rectTailStep d z) := by
  have hfls : ⌊z.s⌋ = 0 := congrArg Prod.fst hfl
  have hflt : ⌊z.t⌋ = -1 := congrArg Prod.snd hfl
  have hfrac : rectFrac z = ⟨z.s, z.t + 1⟩ := by
    unfold rectFrac
    rw [hfls, hflt]
    refine RectElem.ext ?_ ?_ <;> push_cast <;> ring
  have hwne : rectFrac z ≠ ⟨0, 0⟩ := by
    rw [hfrac]
    intro h
    have hs : z.s = 0 := congrArg RectElem.s h
    have ht : z.t + 1 = 0 := congrArg RectElem.t h
    exact hne (RectElem.ext hs (by linarith))
  unfold rectStep rectTailStep
  show (if rectFrac z = ⟨0, 0⟩ then none else some (rectInv d (rectFrac z))) = _
  rw [if_neg hwne, hfrac]

private lemma rectOrbit_succ_of_step {d : ℕ} {z u v : RectElem} {m : ℕ}
    (hm : rectOrbit d z m = some u) (hs : rectStep d u = some v) :
    rectOrbit d z (m + 1) = some v := by
  rw [rectOrbit.eq_2, hm]
  exact hs

lemma rectOrbit_tail_iterate {d : ℕ} {z₀ w₀ : RectElem} {N : ℕ}
    (hN : rectOrbit d z₀ N = some w₀)
    (htail : ∀ n ≥ N, ∃ w : RectElem, rectOrbit d z₀ n = some w ∧ rectFloor w = (0, -1)) :
    ∀ k : ℕ,
      rectOrbit d z₀ (N + k) = some ((rectTailStep d)^[k] w₀) ∧
      (rectTailStep d)^[k] w₀ ≠ ⟨0, -1⟩ ∧
      rectFloor ((rectTailStep d)^[k] w₀) = (0, -1) := by
  intro k
  induction k with
  | zero =>
    rcases htail N le_rfl with ⟨w, hw, hfl⟩
    have hweq : w = w₀ := Option.some.inj (hw.symm.trans hN)
    subst hweq
    have hne : w ≠ ⟨0, -1⟩ := by
      intro h0
      rcases htail (N + 1) (Nat.le_succ N) with ⟨w1, hw1, _⟩
      have hnone : rectOrbit d z₀ (N + 1) = none := by
        simp [rectOrbit, hw, h0, rectStep, rectFrac]
      rw [hnone] at hw1
      cases hw1
    exact ⟨by simpa using hN, hne, hfl⟩
  | succ k ih =>
    rcases ih with ⟨horb, hne, hfl⟩
    have hstep := rectStep_eq_rectTailStep_of_floor (d := d) hfl hne
    have horb_next : rectOrbit d z₀ (N + (k + 1)) = some ((rectTailStep d)^[k + 1] w₀) := by
      rw [← Nat.add_assoc, rectOrbit, horb]
      exact hstep.trans (congrArg some (Function.iterate_succ_apply' _ _ _).symm)
    rcases htail (N + (k + 1)) (by omega) with ⟨w', hw', hfl'⟩
    have hweq : w' = (rectTailStep d)^[k + 1] w₀ := Option.some.inj (hw'.symm.trans horb_next)
    subst hweq
    have hne' : (rectTailStep d)^[k + 1] w₀ ≠ ⟨0, -1⟩ := by
      intro h0
      rcases htail (N + (k + 1) + 1) (by omega) with ⟨w2, hw2, _⟩
      have hnone : rectOrbit d z₀ (N + (k + 1) + 1) = none := by
        rw [rectOrbit, horb_next, h0]
        simp [rectStep, rectFrac]
      rw [hnone] at hw2
      cases hw2
    exact ⟨horb_next, hne', hfl'⟩

lemma rat_sq_eq_int_implies_int_sq {q : ℚ} {m : ℤ} (hq : q ^ 2 = (m : ℚ)) :
    ∃ k : ℤ, k ^ 2 = m := by
  have h1 : (q.num : ℚ) ^ 2 = (m : ℚ) * (q.den : ℚ) ^ 2 := by
    have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have hnd := Rat.num_div_den q
    rw [← hnd] at hq
    field_simp [hd] at hq
    linarith
  have h2 : q.num ^ 2 = m * (q.den : ℤ) ^ 2 := by exact_mod_cast h1
  have hden_dvd : q.den ∣ q.num.natAbs * q.num.natAbs := by
    have hnat := congrArg Int.natAbs h2
    simp only [sq, Int.natAbs_mul, Int.natAbs_natCast] at hnat
    exact ⟨m.natAbs * q.den, by linarith⟩
  have hcop : Nat.Coprime q.den (q.num.natAbs * q.num.natAbs) :=
    q.reduced.symm.mul_right q.reduced.symm
  have hden1 : q.den ∣ 1 := by
    have hmul : q.den ∣ (q.num.natAbs * q.num.natAbs) * 1 := by simpa using hden_dvd
    exact hcop.dvd_of_dvd_mul_left hmul
  have hqden : q.den = 1 := Nat.eq_one_of_dvd_one hden1
  refine ⟨q.num, ?_⟩
  rw [hqden] at h2
  simpa using h2

lemma not_rat_sq_eq_two (q : ℚ) : q ^ 2 ≠ 2 := by
  intro h
  rcases rat_sq_eq_int_implies_int_sq (m := 2) h with ⟨k, hk⟩
  have hnat : k.natAbs ^ 2 = 2 := by
    have := congrArg Int.natAbs hk
    simpa [sq, Int.natAbs_mul] using this
  obtain ⟨n, hn⟩ : ∃ n, k.natAbs = n := ⟨_, rfl⟩
  rw [hn] at hnat
  rcases Nat.lt_or_ge n 2 with hle | hge
  · interval_cases n <;> norm_num at hnat
  · nlinarith

lemma not_rat_sq_eq_three (q : ℚ) : q ^ 2 ≠ 3 := by
  intro h
  rcases rat_sq_eq_int_implies_int_sq (m := 3) h with ⟨k, hk⟩
  have hnat : k.natAbs ^ 2 = 3 := by
    have := congrArg Int.natAbs hk
    simpa [sq, Int.natAbs_mul] using this
  obtain ⟨n, hn⟩ : ∃ n, k.natAbs = n := ⟨_, rfl⟩
  rw [hn] at hnat
  rcases Nat.lt_or_ge n 2 with hle | hge
  · interval_cases n <;> norm_num at hnat
  · nlinarith

lemma not_rat_sq_eq_d_mul_d_sub_four {d : ℕ} (hd : 5 ≤ d) (q : ℚ) :
    q ^ 2 ≠ (d : ℚ) * ((d : ℚ) - 4) := by
  intro h
  have hm : q ^ 2 = (((d : ℤ) * ((d : ℤ) - 4) : ℤ) : ℚ) := by
    push_cast
    exact h
  rcases rat_sq_eq_int_implies_int_sq hm with ⟨k, hk⟩
  have hnat : k.natAbs ^ 2 = d * (d - 4) := by
    have hpos : (0 : ℤ) ≤ (d : ℤ) * ((d : ℤ) - 4) := by nlinarith
    have h1 := congrArg Int.natAbs hk
    have h2 : ((d : ℤ) * ((d : ℤ) - 4)).natAbs = d * (d - 4) := by
      have h4 : ((d : ℤ) - 4) = ((d - 4 : ℕ) : ℤ) := by omega
      rw [h4, ← Nat.cast_mul, Int.natAbs_natCast]
    rw [h2] at h1
    simpa [sq, Int.natAbs_mul] using h1
  have hlow : (d - 3) ^ 2 < d * (d - 4) := by
    have : (d - 3) * (d - 3) < d * (d - 4) := by
      zify [show 3 ≤ d by omega, show 4 ≤ d by omega]
      nlinarith
    simpa [sq] using this
  have hhigh : d * (d - 4) < (d - 2) ^ 2 := by
    have : d * (d - 4) < (d - 2) * (d - 2) := by
      zify [show 2 ≤ d by omega, show 4 ≤ d by omega]
      nlinarith
    simpa [sq] using this
  by_cases hle : k.natAbs ≤ d - 3
  · have : k.natAbs ^ 2 ≤ (d - 3) ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  · have hge : d - 2 ≤ k.natAbs := by omega
    have : (d - 2) ^ 2 ≤ k.natAbs ^ 2 := Nat.pow_le_pow_left hge 2
    omega

/-! ## Elliptic Classification (`d = 1, 2, 3`) -/

lemma rectTailStep_d1_period3 {z : RectElem}
    (h0 : z ≠ ⟨0, -1⟩) (h1 : rectTailStep 1 z ≠ ⟨0, -1⟩) :
    (rectTailStep 1)^[3] z = z ∧ rectTailStep 1 z ≠ z := by
  have hτ2 : ((Real.sqrt ((1 : ℕ) : ℝ) : ℂ) * Complex.I) ^ 2 = -1 := by
    simp [Complex.I_sq]
  set τ : ℂ := (Real.sqrt ((1 : ℕ) : ℝ) : ℂ) * Complex.I
  set ζ : ℂ := rectToComplex 1 z
  have hz0 : ζ + τ ≠ 0 := by
    intro heq
    apply h0
    apply rectToComplex_inj (d := 1) le_rfl
    have hneg : rectToComplex 1 ⟨0, -1⟩ = -τ := by
      simp [rectToComplex, τ]
    rw [hneg]
    exact eq_neg_of_add_eq_zero_left heq
  have hM1 : rectToComplex 1 (rectTailStep 1 z) = (ζ + τ)⁻¹ :=
    rectToComplex_rectTailStep le_rfl h0
  have hz1 : (ζ + τ)⁻¹ + τ ≠ 0 := by
    intro heq
    apply h1
    apply rectToComplex_inj (d := 1) le_rfl
    rw [hM1]
    have hneg : rectToComplex 1 ⟨0, -1⟩ = -τ := by simp [rectToComplex, τ]
    rw [hneg]
    exact eq_neg_of_add_eq_zero_left heq
  have hζ_ne0 : ζ ≠ 0 := by
    intro hzero
    apply hz1
    rw [hzero, zero_add]
    have hτne : τ ≠ 0 := by
      intro ht
      rw [ht] at hτ2
      norm_num at hτ2
    field_simp [hτne]
    linear_combination hτ2
  have hM2_eq : ((ζ + τ)⁻¹ + τ)⁻¹ = (ζ + τ) / (τ * ζ) := by
    have hstep : (ζ + τ)⁻¹ + τ = (τ * ζ) / (ζ + τ) := by
      rw [eq_div_iff hz0, add_mul, inv_mul_cancel₀ hz0]
      linear_combination hτ2
    rw [hstep, inv_div]
  have hM2_ne : (rectTailStep 1)^[2] z ≠ ⟨0, -1⟩ := by
    intro heq
    have hc : rectToComplex 1 ((rectTailStep 1)^[2] z) = -τ := by
      rw [heq]
      simp [rectToComplex, τ]
    have hm2 : rectToComplex 1 ((rectTailStep 1)^[2] z) = ((ζ + τ)⁻¹ + τ)⁻¹ := by
      change rectToComplex 1 (rectTailStep 1 (rectTailStep 1 z)) = _
      rw [rectToComplex_rectTailStep le_rfl h1, hM1]
    rw [hm2, hM2_eq] at hc
    have hτne : τ ≠ 0 := by
      intro ht
      rw [ht] at hτ2
      norm_num at hτ2
    have hden : τ * ζ ≠ 0 := mul_ne_zero hτne hζ_ne0
    field_simp [hden] at hc
    have : τ = 0 := by linear_combination hc - ζ * hτ2
    exact hτne this
  have hM3 : rectToComplex 1 ((rectTailStep 1)^[3] z) = ζ := by
    change rectToComplex 1 (rectTailStep 1 ((rectTailStep 1)^[2] z)) = ζ
    rw [rectToComplex_rectTailStep le_rfl hM2_ne]
    have hm2 : rectToComplex 1 ((rectTailStep 1)^[2] z) = (ζ + τ) / (τ * ζ) := by
      change rectToComplex 1 (rectTailStep 1 (rectTailStep 1 z)) = _
      rw [rectToComplex_rectTailStep le_rfl h1, hM1, hM2_eq]
    rw [hm2]
    have hτne : τ ≠ 0 := by
      intro ht
      rw [ht] at hτ2
      norm_num at hτ2
    have hden : τ * ζ ≠ 0 := mul_ne_zero hτne hζ_ne0
    have h1 : (ζ + τ) / (τ * ζ) + τ = 1 / ζ := by
      rw [eq_div_iff hζ_ne0, add_mul]
      have hdiv : (ζ + τ) / (τ * ζ) * ζ = (ζ + τ) / τ := by
        rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hζ_ne0]
      rw [hdiv]
      have hmul : ((ζ + τ) / τ + τ * ζ) * τ = 1 * τ := by
        rw [add_mul, div_mul_cancel₀ _ hτne]
        linear_combination ζ * hτ2
      exact mul_right_cancel₀ hτne hmul
    rw [h1, one_div, inv_inv]
  have hper : (rectTailStep 1)^[3] z = z := rectToComplex_inj le_rfl hM3
  have hnofix : rectTailStep 1 z ≠ z := by
    intro hfix
    have hc : (ζ + τ)⁻¹ = ζ := hM1.symm.trans (congrArg (rectToComplex 1) hfix)
    have hquad : ζ * (ζ + τ) = 1 := by
      have h' : (ζ + τ) * (ζ + τ)⁻¹ = (ζ + τ) * ζ := by rw [hc]
      rw [mul_inv_cancel₀ hz0] at h'
      linear_combination -h'
    have hre := congrArg Complex.re hquad
    have him := congrArg Complex.im hquad
    simp only [ζ, τ, rectToComplex, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, one_mul,
      Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
      Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im,
      mul_zero, sub_zero, add_zero, mul_one, zero_mul, zero_add] at hre him
    have hre_q : z.s ^ 2 - z.t ^ 2 - z.t = 1 := by
      have : (z.s : ℝ) ^ 2 - (z.t : ℝ) ^ 2 - (z.t : ℝ) = 1 := by linarith
      exact_mod_cast this
    have him_q : z.s * (2 * z.t + 1) = 0 := by
      have : (z.s : ℝ) * (2 * (z.t : ℝ) + 1) = 0 := by linarith
      exact_mod_cast this
    rcases mul_eq_zero.mp him_q with hs0 | ht
    · rw [hs0] at hre_q
      have : (z.t + 1 / 2) ^ 2 + 3 / 4 = 0 := by linarith
      have hsq : 0 ≤ (z.t + 1 / 2) ^ 2 := sq_nonneg _
      linarith
    · have htval : z.t = -1 / 2 := by linarith
      rw [htval] at hre_q
      have hsq3 : (2 * z.s) ^ 2 = 3 := by linarith
      exact not_rat_sq_eq_three (2 * z.s) hsq3
  exact ⟨hper, hnofix⟩

lemma rectTailStep_d2_period4 {z : RectElem}
    (h0 : z ≠ ⟨0, -1⟩)
    (h1 : rectTailStep 2 z ≠ ⟨0, -1⟩)
    (h2 : (rectTailStep 2)^[2] z ≠ ⟨0, -1⟩) :
    (rectTailStep 2)^[4] z = z ∧ (rectTailStep 2)^[2] z ≠ z := by
  set τ : ℂ := (Real.sqrt ((2 : ℕ) : ℝ) : ℂ) * Complex.I
  have hτ2 : τ ^ 2 = -2 := by
    simp only [τ, mul_pow, Complex.I_sq]
    have hsq : (Real.sqrt ((2 : ℕ) : ℝ) : ℂ) ^ 2 = (2 : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
      norm_num
    rw [hsq]
    ring
  have hτne : τ ≠ 0 := by
    intro ht
    rw [ht] at hτ2
    norm_num at hτ2
  set ζ : ℂ := rectToComplex 2 z
  have hneg : rectToComplex 2 ⟨0, -1⟩ = -τ := by simp [rectToComplex, τ]
  have hz0 : ζ + τ ≠ 0 := by
    intro heq
    exact h0 (rectToComplex_inj (d := 2) (by omega) (by rw [hneg]; exact eq_neg_of_add_eq_zero_left heq))
  have hM1 : rectToComplex 2 (rectTailStep 2 z) = (ζ + τ)⁻¹ :=
    rectToComplex_rectTailStep (by omega) h0
  have hz1 : (ζ + τ)⁻¹ + τ ≠ 0 := by
    intro heq
    exact h1 (rectToComplex_inj (d := 2) (by omega) (by rw [hM1, hneg]; exact eq_neg_of_add_eq_zero_left heq))
  have hden2 : τ * ζ - 1 ≠ 0 := by
    intro heq
    apply hz1
    field_simp [hz0]
    linear_combination heq + hτ2
  have hM2 : rectToComplex 2 ((rectTailStep 2)^[2] z) = (ζ + τ) / (τ * ζ - 1) := by
    change rectToComplex 2 (rectTailStep 2 (rectTailStep 2 z)) = _
    rw [rectToComplex_rectTailStep (by omega) h1, hM1]
    have hstep : (ζ + τ)⁻¹ + τ = (τ * ζ - 1) / (ζ + τ) := by
      rw [eq_div_iff hz0, add_mul, inv_mul_cancel₀ hz0]
      linear_combination hτ2
    rw [hstep, inv_div]
  have hz2 : (ζ + τ) / (τ * ζ - 1) + τ ≠ 0 := by
    intro heq
    exact h2 (rectToComplex_inj (d := 2) (by omega) (by rw [hM2, hneg]; exact eq_neg_of_add_eq_zero_left heq))
  have hζ_ne0 : ζ ≠ 0 := by
    intro hzero
    apply hz2
    rw [hzero]
    field_simp
    try ring
  have hM3 : rectToComplex 2 ((rectTailStep 2)^[3] z) = (τ * ζ - 1) / (-ζ) := by
    change rectToComplex 2 (rectTailStep 2 ((rectTailStep 2)^[2] z)) = _
    rw [rectToComplex_rectTailStep (by omega) h2, hM2]
    have hstep : (ζ + τ) / (τ * ζ - 1) + τ = (-ζ) / (τ * ζ - 1) := by
      rw [eq_div_iff hden2, add_mul, div_mul_cancel₀ _ hden2]
      linear_combination ζ * hτ2
    rw [hstep, inv_div]
  have h3 : (rectTailStep 2)^[3] z ≠ ⟨0, -1⟩ := by
    intro heq
    have hc : (τ * ζ - 1) / (-ζ) = -τ := by
      rw [← hM3, heq, hneg]
    have hnegζ : -ζ ≠ 0 := neg_ne_zero.mpr hζ_ne0
    rw [div_eq_iff hnegζ] at hc
    have : (-1 : ℂ) = 0 := by linear_combination hc
    norm_num at this
  have hM4 : rectToComplex 2 ((rectTailStep 2)^[4] z) = ζ := by
    change rectToComplex 2 (rectTailStep 2 ((rectTailStep 2)^[3] z)) = ζ
    rw [rectToComplex_rectTailStep (by omega) h3, hM3]
    have hnegζ : -ζ ≠ 0 := neg_ne_zero.mpr hζ_ne0
    have hsum : (τ * ζ - 1) / (-ζ) + τ = 1 / ζ := by
      field_simp [hnegζ, hζ_ne0]
      try ring
    rw [hsum]
    field_simp [hζ_ne0]
  have hper : (rectTailStep 2)^[4] z = z := rectToComplex_inj (by omega) hM4
  have hno2 : (rectTailStep 2)^[2] z ≠ z := by
    intro hfix2
    have hc : (ζ + τ) / (τ * ζ - 1) = ζ := hM2.symm.trans (congrArg (rectToComplex 2) hfix2)
    rw [div_eq_iff hden2] at hc
    have hquad : τ * ζ ^ 2 - 2 * ζ - τ = 0 := by linear_combination -hc
    -- Divide by τ (using τ⁻¹ = -τ/2): ζ^2 + τ ζ - 1 = 0
    have hquad2 : ζ ^ 2 + τ * ζ - 1 = 0 := by
      have := congrArg (fun x => τ * x) hquad
      have h2 : -2 * (ζ ^ 2 + τ * ζ - 1) = 0 := by
        linear_combination this - (ζ ^ 2 - 1) * hτ2
      have hne2 : (-2 : ℂ) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp h2).resolve_left hne2
    have hre := congrArg Complex.re hquad2
    have him := congrArg Complex.im hquad2
    have hsq2 : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hsqrt2_ne : Real.sqrt (2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    simp only [ζ, τ, rectToComplex, Nat.cast_ofNat, sq, Complex.sub_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.ratCast_re, Complex.ratCast_im, Complex.one_re, Complex.one_im,
      Complex.zero_re, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.zero_im,
      mul_zero, sub_zero, add_zero, mul_one, zero_mul, zero_add] at hre him
    have him_r : ((z.s : ℝ) * (2 * (z.t : ℝ) + 1)) * Real.sqrt 2 = 0 := by
      linear_combination him
    have him_q : z.s * (2 * z.t + 1) = 0 := by
      have := (mul_eq_zero.mp him_r).resolve_right hsqrt2_ne
      exact_mod_cast this
    have hre_q : z.s ^ 2 - 2 * z.t ^ 2 - 2 * z.t - 1 = 0 := by
      have : (z.s : ℝ) ^ 2 - 2 * (z.t : ℝ) ^ 2 - 2 * (z.t : ℝ) - 1 = 0 := by
        linear_combination hre + ((z.t : ℝ) ^ 2 + (z.t : ℝ)) * hsq2
      exact_mod_cast this
    rcases mul_eq_zero.mp him_q with hs0 | ht
    · rw [hs0] at hre_q
      have : 2 * (z.t + 1 / 2) ^ 2 + 1 / 2 = 0 := by linarith
      have hsq : 0 ≤ (z.t + 1 / 2) ^ 2 := sq_nonneg _
      linarith
    · have htval : z.t = -1 / 2 := by linarith
      rw [htval] at hre_q
      have hsq : (2 * z.s) ^ 2 = 2 := by linarith
      exact not_rat_sq_eq_two (2 * z.s) hsq
  exact ⟨hper, hno2⟩

lemma rectTailStep_d3_period6 {z : RectElem}
    (h0 : z ≠ ⟨0, -1⟩)
    (h1 : rectTailStep 3 z ≠ ⟨0, -1⟩)
    (h2 : (rectTailStep 3)^[2] z ≠ ⟨0, -1⟩)
    (h3 : (rectTailStep 3)^[3] z ≠ ⟨0, -1⟩)
    (h4 : (rectTailStep 3)^[4] z ≠ ⟨0, -1⟩) :
    (rectTailStep 3)^[6] z = z ∧
      ((z = ⟨1 / 2, -1 / 2⟩ ∨ z = ⟨-1 / 2, -1 / 2⟩) → rectTailStep 3 z = z) ∧
      (z ≠ ⟨1 / 2, -1 / 2⟩ → z ≠ ⟨-1 / 2, -1 / 2⟩ →
        (rectTailStep 3)^[2] z ≠ z ∧ (rectTailStep 3)^[3] z ≠ z) := by
  set τ : ℂ := (Real.sqrt ((3 : ℕ) : ℝ) : ℂ) * Complex.I
  have hτ2 : τ ^ 2 = -3 := by
    simp only [τ, mul_pow, Complex.I_sq]
    have hsq : (Real.sqrt ((3 : ℕ) : ℝ) : ℂ) ^ 2 = (3 : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
      norm_num
    rw [hsq]
    ring
  have hτne : τ ≠ 0 := by
    intro ht
    rw [ht] at hτ2
    norm_num at hτ2
  set ζ : ℂ := rectToComplex 3 z
  have hneg : rectToComplex 3 ⟨0, -1⟩ = -τ := by simp [rectToComplex, τ]
  have hz0 : ζ + τ ≠ 0 := by
    intro heq
    exact h0 (rectToComplex_inj (d := 3) (by omega) (by rw [hneg]; exact eq_neg_of_add_eq_zero_left heq))
  have hM1 : rectToComplex 3 (rectTailStep 3 z) = (ζ + τ)⁻¹ :=
    rectToComplex_rectTailStep (by omega) h0
  have hz1 : (ζ + τ)⁻¹ + τ ≠ 0 := by
    intro heq
    exact h1 (rectToComplex_inj (d := 3) (by omega) (by rw [hM1, hneg]; exact eq_neg_of_add_eq_zero_left heq))
  have hden2 : τ * ζ - 2 ≠ 0 := by
    intro heq
    apply hz1
    field_simp [hz0]
    linear_combination heq + hτ2
  have hM2 : rectToComplex 3 ((rectTailStep 3)^[2] z) = (ζ + τ) / (τ * ζ - 2) := by
    change rectToComplex 3 (rectTailStep 3 (rectTailStep 3 z)) = _
    rw [rectToComplex_rectTailStep (by omega) h1, hM1]
    have hstep : (ζ + τ)⁻¹ + τ = (τ * ζ - 2) / (ζ + τ) := by
      rw [eq_div_iff hz0, add_mul, inv_mul_cancel₀ hz0]
      linear_combination hτ2
    rw [hstep, inv_div]
  have hz2 : (ζ + τ) / (τ * ζ - 2) + τ ≠ 0 := by
    intro heq
    exact h2 (rectToComplex_inj (d := 3) (by omega) (by rw [hM2, hneg]; exact eq_neg_of_add_eq_zero_left heq))
  have hstep3 : (ζ + τ) / (τ * ζ - 2) + τ = (-2 * ζ - τ) / (τ * ζ - 2) := by
    rw [eq_div_iff hden2, add_mul, div_mul_cancel₀ _ hden2]
    linear_combination ζ * hτ2
  have hden3 : -2 * ζ - τ ≠ 0 := by
    intro heq
    apply hz2
    rw [hstep3, heq, zero_div]
  have hM3 : rectToComplex 3 ((rectTailStep 3)^[3] z) = (τ * ζ - 2) / (-2 * ζ - τ) := by
    change rectToComplex 3 (rectTailStep 3 ((rectTailStep 3)^[2] z)) = _
    rw [rectToComplex_rectTailStep (by omega) h2, hM2, hstep3, inv_div]
  have hz3 : (τ * ζ - 2) / (-2 * ζ - τ) + τ ≠ 0 := by
    intro heq
    exact h3 (rectToComplex_inj (d := 3) (by omega) (by rw [hM3, hneg]; exact eq_neg_of_add_eq_zero_left heq))
  have hstep4 : (τ * ζ - 2) / (-2 * ζ - τ) + τ = (-τ * ζ + 1) / (-2 * ζ - τ) := by
    rw [eq_div_iff hden3, add_mul, div_mul_cancel₀ _ hden3]
    linear_combination -hτ2
  have hden4 : -τ * ζ + 1 ≠ 0 := by
    intro heq
    apply hz3
    rw [hstep4, heq, zero_div]
  have hM4 : rectToComplex 3 ((rectTailStep 3)^[4] z) = (-2 * ζ - τ) / (-τ * ζ + 1) := by
    change rectToComplex 3 (rectTailStep 3 ((rectTailStep 3)^[3] z)) = _
    rw [rectToComplex_rectTailStep (by omega) h3, hM3, hstep4, inv_div]
  have hz4 : (-2 * ζ - τ) / (-τ * ζ + 1) + τ ≠ 0 := by
    intro heq
    exact h4 (rectToComplex_inj (d := 3) (by omega) (by rw [hM4, hneg]; exact eq_neg_of_add_eq_zero_left heq))
  have hζ_ne0 : ζ ≠ 0 := by
    intro hzero
    apply hz4
    rw [hzero]
    field_simp
    try ring
  have hM5 : rectToComplex 3 ((rectTailStep 3)^[5] z) = (-τ * ζ + 1) / ζ := by
    change rectToComplex 3 (rectTailStep 3 ((rectTailStep 3)^[4] z)) = _
    rw [rectToComplex_rectTailStep (by omega) h4, hM4]
    have hstep5 : (-2 * ζ - τ) / (-τ * ζ + 1) + τ = ζ / (-τ * ζ + 1) := by
      rw [eq_div_iff hden4, add_mul, div_mul_cancel₀ _ hden4]
      linear_combination -ζ * hτ2
    rw [hstep5, inv_div]
  have h5 : (rectTailStep 3)^[5] z ≠ ⟨0, -1⟩ := by
    intro heq
    have hc : (-τ * ζ + 1) / ζ = -τ := by
      rw [← hM5, heq, hneg]
    rw [div_eq_iff hζ_ne0] at hc
    have : (1 : ℂ) = 0 := by linear_combination hc
    norm_num at this
  have hM6 : rectToComplex 3 ((rectTailStep 3)^[6] z) = ζ := by
    change rectToComplex 3 (rectTailStep 3 ((rectTailStep 3)^[5] z)) = ζ
    rw [rectToComplex_rectTailStep (by omega) h5, hM5]
    have hsum : (-τ * ζ + 1) / ζ + τ = 1 / ζ := by
      field_simp [hζ_ne0]
      try ring
    rw [hsum]
    field_simp [hζ_ne0]
  have hper : (rectTailStep 3)^[6] z = z := rectToComplex_inj (by omega) hM6
  have hquad_classify : ζ ^ 2 + τ * ζ - 1 = 0 → z = ⟨1 / 2, -1 / 2⟩ ∨ z = ⟨-1 / 2, -1 / 2⟩ := by
    intro hq
    have hre := congrArg Complex.re hq
    have him := congrArg Complex.im hq
    have hsq3 : Real.sqrt (3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hsqrt3_ne : Real.sqrt (3 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    simp only [ζ, τ, rectToComplex, Nat.cast_ofNat, sq, Complex.sub_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.ratCast_re, Complex.ratCast_im, Complex.one_re, Complex.one_im,
      Complex.zero_re, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.zero_im,
      mul_zero, sub_zero, add_zero, mul_one, zero_mul, zero_add] at hre him
    have him_r : ((z.s : ℝ) * (2 * (z.t : ℝ) + 1)) * Real.sqrt 3 = 0 := by
      linear_combination him
    have him_q : z.s * (2 * z.t + 1) = 0 := by
      have := (mul_eq_zero.mp him_r).resolve_right hsqrt3_ne
      exact_mod_cast this
    have hre_q : z.s ^ 2 - 3 * z.t ^ 2 - 3 * z.t - 1 = 0 := by
      have : (z.s : ℝ) ^ 2 - 3 * (z.t : ℝ) ^ 2 - 3 * (z.t : ℝ) - 1 = 0 := by
        linear_combination hre + ((z.t : ℝ) ^ 2 + (z.t : ℝ)) * hsq3
      exact_mod_cast this
    rcases mul_eq_zero.mp him_q with hs0 | ht
    · rw [hs0] at hre_q
      have : 3 * (z.t + 1 / 2) ^ 2 + 1 / 4 = 0 := by linarith
      have hsq : 0 ≤ (z.t + 1 / 2) ^ 2 := sq_nonneg _
      linarith
    · have htval : z.t = -1 / 2 := by linarith
      rw [htval] at hre_q
      have hfac : (z.s - 1 / 2) * (z.s + 1 / 2) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hs1 | hs2
      · left; exact RectElem.ext (by linarith) htval
      · right; exact RectElem.ext (by linarith) htval
  have hfixed : (z = ⟨1 / 2, -1 / 2⟩ ∨ z = ⟨-1 / 2, -1 / 2⟩) → rectTailStep 3 z = z := by
    rintro (rfl | rfl) <;> (unfold rectTailStep rectInv rectNorm; apply RectElem.ext <;> norm_num)
  have hmin : z ≠ ⟨1 / 2, -1 / 2⟩ → z ≠ ⟨-1 / 2, -1 / 2⟩ →
      (rectTailStep 3)^[2] z ≠ z ∧ (rectTailStep 3)^[3] z ≠ z := by
    intro hne1 hne2
    constructor
    · intro hfix2
      have hc : (ζ + τ) / (τ * ζ - 2) = ζ := hM2.symm.trans (congrArg (rectToComplex 3) hfix2)
      rw [div_eq_iff hden2] at hc
      have hq : τ * (ζ ^ 2 + τ * ζ - 1) = 0 := by
        linear_combination -hc + ζ * hτ2
      rcases hquad_classify ((mul_eq_zero.mp hq).resolve_left hτne) with h | h
      · exact hne1 h
      · exact hne2 h
    · intro hfix3
      have hc : (τ * ζ - 2) / (-2 * ζ - τ) = ζ := hM3.symm.trans (congrArg (rectToComplex 3) hfix3)
      rw [div_eq_iff hden3] at hc
      have hq : (-2 : ℂ) * (ζ ^ 2 + τ * ζ - 1) = 0 := by linear_combination -hc
      have hne_m2 : (-2 : ℂ) ≠ 0 := by norm_num
      rcases hquad_classify ((mul_eq_zero.mp hq).resolve_left hne_m2) with h | h
      · exact hne1 h
      · exact hne2 h
  exact ⟨hper, hfixed, hmin⟩

/-- Standalone two-way periodicity characterization of the elliptic constant-digit Möbius map
`M_d(z) = 1 / (z + √(-d))` for `d ∈ {1, 2, 3}`, explicitly excluding the forward poles `-√(-d)`:
- `d = 1`: exact minimal period `3` (no fixed point in `ℚ(√(-1))`);
- `d = 2`: exact minimal period `4` (no period-1 or period-2 point in `ℚ(√(-2))`);
- `d = 3`: fixed iff `z = ±1/2 - √(-3)/2`, otherwise exact minimal period `6`. -/
theorem rect_elliptic_mobius_period (z : RectElem) :
    ((z ≠ ⟨0, -1⟩ ∧ rectTailStep 1 z ≠ ⟨0, -1⟩) →
      (rectTailStep 1)^[3] z = z ∧ rectTailStep 1 z ≠ z) ∧
    ((z ≠ ⟨0, -1⟩ ∧ rectTailStep 2 z ≠ ⟨0, -1⟩ ∧ (rectTailStep 2)^[2] z ≠ ⟨0, -1⟩) →
      (rectTailStep 2)^[4] z = z ∧ (rectTailStep 2)^[2] z ≠ z) ∧
    ((z ≠ ⟨0, -1⟩ ∧ rectTailStep 3 z ≠ ⟨0, -1⟩ ∧ (rectTailStep 3)^[2] z ≠ ⟨0, -1⟩ ∧
        (rectTailStep 3)^[3] z ≠ ⟨0, -1⟩ ∧ (rectTailStep 3)^[4] z ≠ ⟨0, -1⟩) →
      (rectTailStep 3)^[6] z = z ∧
      (rectTailStep 3 z = z ↔ z = ⟨1 / 2, -1 / 2⟩ ∨ z = ⟨-1 / 2, -1 / 2⟩) ∧
      (z ≠ ⟨1 / 2, -1 / 2⟩ → z ≠ ⟨-1 / 2, -1 / 2⟩ →
        (rectTailStep 3)^[2] z ≠ z ∧ (rectTailStep 3)^[3] z ≠ z)) := by
  refine ⟨fun h => rectTailStep_d1_period3 h.1 h.2,
          fun h => rectTailStep_d2_period4 h.1 h.2.1 h.2.2,
          fun h => ?_⟩
  rcases rectTailStep_d3_period6 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 with ⟨hp6, hfix, hmin⟩
  refine ⟨hp6, ⟨?_, hfix⟩, hmin⟩
  intro hfz
  by_contra hnot
  push Not at hnot
  have h2 := (hmin hnot.1 hnot.2).1
  apply h2
  change rectTailStep 3 (rectTailStep 3 z) = z
  rw [hfz, hfz]

/-- Complete classification of rectangular floor continued fractions for `d ∈ {1, 2, 3}`:
every `z ∈ ℚ(√(-d))` either terminates in `ℤ[√(-d)]` or enters a periodic tail with constant
digit `-√(-d)` of exact minimal period `3` (`d = 1`), `4` (`d = 2`), or `6` (or the unique fixed
point `(1 - √(-3)) / 2` for `d = 3`). -/
theorem rect_elliptic_classification (z : RectElem) :
    (RectTerminates 1 z ∨
      ∃ N : ℕ, ∃ w : RectElem, rectOrbit 1 z N = some w ∧
        (∀ k : ℕ, rectOrbit 1 z (N + k) = some ((rectTailStep 1)^[k] w) ∧
          rectFloor ((rectTailStep 1)^[k] w) = (0, -1)) ∧
        (rectTailStep 1)^[3] w = w ∧ rectTailStep 1 w ≠ w) ∧
    (RectTerminates 2 z ∨
      ∃ N : ℕ, ∃ w : RectElem, rectOrbit 2 z N = some w ∧
        (∀ k : ℕ, rectOrbit 2 z (N + k) = some ((rectTailStep 2)^[k] w) ∧
          rectFloor ((rectTailStep 2)^[k] w) = (0, -1)) ∧
        (rectTailStep 2)^[4] w = w ∧ (rectTailStep 2)^[2] w ≠ w) ∧
    (RectTerminates 3 z ∨
      ∃ N : ℕ, ∃ w : RectElem, rectOrbit 3 z N = some w ∧
        (∀ k : ℕ, rectOrbit 3 z (N + k) = some ((rectTailStep 3)^[k] w) ∧
          rectFloor ((rectTailStep 3)^[k] w) = (0, -1)) ∧
        ((w = ⟨1 / 2, -1 / 2⟩ ∧ rectTailStep 3 w = w) ∨
          ((rectTailStep 3)^[6] w = w ∧ (rectTailStep 3)^[2] w ≠ w ∧
            (rectTailStep 3)^[3] w ≠ w))) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases rect_eventually_constant_digit 1 le_rfl z with hterm | ⟨N, htail⟩
    · exact Or.inl hterm
    · right
      rcases htail N le_rfl with ⟨w, hw, _⟩
      have hit := rectOrbit_tail_iterate hw htail
      have hp := rectTailStep_d1_period3 (hit 0).2.1 (hit 1).2.1
      exact ⟨N, w, hw, fun k => ⟨(hit k).1, (hit k).2.2⟩, hp.1, hp.2⟩
  · rcases rect_eventually_constant_digit 2 (by omega) z with hterm | ⟨N, htail⟩
    · exact Or.inl hterm
    · right
      rcases htail N le_rfl with ⟨w, hw, _⟩
      have hit := rectOrbit_tail_iterate hw htail
      have hp := rectTailStep_d2_period4 (hit 0).2.1 (hit 1).2.1 (hit 2).2.1
      exact ⟨N, w, hw, fun k => ⟨(hit k).1, (hit k).2.2⟩, hp.1, hp.2⟩
  · rcases rect_eventually_constant_digit 3 (by omega) z with hterm | ⟨N, htail⟩
    · exact Or.inl hterm
    · right
      rcases htail N le_rfl with ⟨w, hw, hflw⟩
      have hit := rectOrbit_tail_iterate hw htail
      have hp := rectTailStep_d3_period6 (hit 0).2.1 (hit 1).2.1 (hit 2).2.1 (hit 3).2.1 (hit 4).2.1
      refine ⟨N, w, hw, fun k => ⟨(hit k).1, (hit k).2.2⟩, ?_⟩
      by_cases hwfix : w = ⟨1 / 2, -1 / 2⟩
      · exact Or.inl ⟨hwfix, hp.2.1 (Or.inl hwfix)⟩
      · right
        have hne_neg : w ≠ ⟨-1 / 2, -1 / 2⟩ := by
          intro heq
          have hfls : ⌊w.s⌋ = 0 := congrArg Prod.fst hflw
          rw [heq] at hfls
          norm_num at hfls
        have hmin := hp.2.2 hwfix hne_neg
        exact ⟨hp.1, hmin.1, hmin.2⟩

/-- Explicit infinite families of pairwise disjoint elliptic cycles for `d = 1, 2, 3`,
including the disjoint `d = 1` 3-cycles starting at `3/4 - i/2` and `2/3 - i/2`:
for every rational `s` in `(1/2, 3/4)` (`d = 1`), `(3/4, 1)` (`d = 2`), or `(1/2, 1)` (`d = 3`),
`⟨s, -1/2⟩` lies on a pure constant-`-τ` cycle of exact period `3`, `4`, or `6`, and distinct
parameters `s₁ ≠ s₂` yield disjoint orbits. -/
theorem rect_elliptic_infinitely_many_disjoint_cycles :
    -- Explicit disjoint d = 1 3-cycles (3/4 - i/2 and 2/3 - i/2)
    (rectOrbit 1 ⟨3 / 4, -1 / 2⟩ 1 = some ⟨12 / 13, -8 / 13⟩ ∧
     rectOrbit 1 ⟨3 / 4, -1 / 2⟩ 2 = some ⟨12 / 13, -5 / 13⟩ ∧
     rectOrbit 1 ⟨3 / 4, -1 / 2⟩ 3 = some ⟨3 / 4, -1 / 2⟩ ∧
     rectOrbit 1 ⟨2 / 3, -1 / 2⟩ 1 = some ⟨24 / 25, -18 / 25⟩ ∧
     rectOrbit 1 ⟨2 / 3, -1 / 2⟩ 2 = some ⟨24 / 25, -7 / 25⟩ ∧
     rectOrbit 1 ⟨2 / 3, -1 / 2⟩ 3 = some ⟨2 / 3, -1 / 2⟩) ∧
    -- Infinite family of pairwise disjoint d = 1 3-cycles on (1/2, 3/4)
    (∀ s : ℚ, 1 / 2 < s → s < 3 / 4 →
      rectOrbit 1 ⟨s, -1 / 2⟩ 3 = some ⟨s, -1 / 2⟩ ∧
      rectOrbit 1 ⟨s, -1 / 2⟩ 1 ≠ some ⟨s, -1 / 2⟩ ∧
      ∀ s' : ℚ, 1 / 2 < s' → s' < 3 / 4 → s' ≠ s →
        ∀ k : ℕ, k < 3 → rectOrbit 1 ⟨s, -1 / 2⟩ k ≠ some ⟨s', -1 / 2⟩) ∧
    -- Infinite family of pairwise disjoint d = 2 4-cycles on (3/4, 1)
    (∀ s : ℚ, 3 / 4 < s → s < 1 →
      rectOrbit 2 ⟨s, -1 / 2⟩ 4 = some ⟨s, -1 / 2⟩ ∧
      rectOrbit 2 ⟨s, -1 / 2⟩ 2 ≠ some ⟨s, -1 / 2⟩ ∧
      ∀ s' : ℚ, 3 / 4 < s' → s' < 1 → s' ≠ s →
        ∀ k : ℕ, k < 4 → rectOrbit 2 ⟨s, -1 / 2⟩ k ≠ some ⟨s', -1 / 2⟩) ∧
    -- Infinite family of pairwise disjoint d = 3 6-cycles on (1/2, 1)
    (∀ s : ℚ, 1 / 2 < s → s < 1 →
      rectOrbit 3 ⟨s, -1 / 2⟩ 6 = some ⟨s, -1 / 2⟩ ∧
      rectOrbit 3 ⟨s, -1 / 2⟩ 2 ≠ some ⟨s, -1 / 2⟩ ∧
      rectOrbit 3 ⟨s, -1 / 2⟩ 3 ≠ some ⟨s, -1 / 2⟩ ∧
      ∀ s' : ℚ, 1 / 2 < s' → s' < 1 → s' ≠ s →
        ∀ k : ℕ, k < 6 → rectOrbit 3 ⟨s, -1 / 2⟩ k ≠ some ⟨s', -1 / 2⟩) := by
  have floor_zero_neg1 : ∀ a b : ℚ, 0 ≤ a → a < 1 → -1 ≤ b → b < 0 →
      rectFloor ⟨a, b⟩ = (0, -1) := by
    intro a b ha0 ha1 hb0 hb1
    unfold rectFloor
    refine Prod.ext ?_ ?_
    · rw [Int.floor_eq_iff]; norm_num; exact ⟨ha0, ha1⟩
    · rw [Int.floor_eq_iff]; norm_num; exact ⟨hb0, hb1⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Explicit d = 1 witnesses
    have hfl : ∀ a b : ℚ, 0 ≤ a → a < 1 → -1 ≤ b → b < 0 → rectFloor ⟨a, b⟩ = (0, -1) :=
      floor_zero_neg1
    have s1_0 : rectStep 1 ⟨3 / 4, -1 / 2⟩ = some ⟨12 / 13, -8 / 13⟩ := by
      rw [rectStep_eq_rectTailStep_of_floor (hfl _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by intro h; have := congrArg RectElem.s h; norm_num at this)]
      unfold rectTailStep rectInv rectNorm; congr 1; apply RectElem.ext <;> norm_num
    have s1_1 : rectStep 1 ⟨12 / 13, -8 / 13⟩ = some ⟨12 / 13, -5 / 13⟩ := by
      rw [rectStep_eq_rectTailStep_of_floor (hfl _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by intro h; have := congrArg RectElem.s h; norm_num at this)]
      unfold rectTailStep rectInv rectNorm; congr 1; apply RectElem.ext <;> norm_num
    have s1_2 : rectStep 1 ⟨12 / 13, -5 / 13⟩ = some ⟨3 / 4, -1 / 2⟩ := by
      rw [rectStep_eq_rectTailStep_of_floor (hfl _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by intro h; have := congrArg RectElem.s h; norm_num at this)]
      unfold rectTailStep rectInv rectNorm; congr 1; apply RectElem.ext <;> norm_num
    have s2_0 : rectStep 1 ⟨2 / 3, -1 / 2⟩ = some ⟨24 / 25, -18 / 25⟩ := by
      rw [rectStep_eq_rectTailStep_of_floor (hfl _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by intro h; have := congrArg RectElem.s h; norm_num at this)]
      unfold rectTailStep rectInv rectNorm; congr 1; apply RectElem.ext <;> norm_num
    have s2_1 : rectStep 1 ⟨24 / 25, -18 / 25⟩ = some ⟨24 / 25, -7 / 25⟩ := by
      rw [rectStep_eq_rectTailStep_of_floor (hfl _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by intro h; have := congrArg RectElem.s h; norm_num at this)]
      unfold rectTailStep rectInv rectNorm; congr 1; apply RectElem.ext <;> norm_num
    have s2_2 : rectStep 1 ⟨24 / 25, -7 / 25⟩ = some ⟨2 / 3, -1 / 2⟩ := by
      rw [rectStep_eq_rectTailStep_of_floor (hfl _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by intro h; have := congrArg RectElem.s h; norm_num at this)]
      unfold rectTailStep rectInv rectNorm; congr 1; apply RectElem.ext <;> norm_num
    simp [rectOrbit, s1_0, s1_1, s1_2, s2_0, s2_1, s2_2]
  · -- Infinite family d = 1
    intro s hs1 hs2
    set N0 : ℚ := s ^ 2 + 1 / 4 with hN0def
    have hN0_pos : 0 < N0 := by rw [hN0def]; positivity
    have hN0_ne : N0 ≠ 0 := ne_of_gt hN0_pos
    have hN0_gt_half : 1 / 2 < N0 := by rw [hN0def]; nlinarith
    have hN0_lt1 : N0 < 1 := by rw [hN0def]; nlinarith
    have hN0_gt_s : s < N0 := by rw [hN0def]; nlinarith [sq_nonneg (s - 1 / 2)]
    set z1 : RectElem := ⟨s / N0, -(1 / 2) / N0⟩
    set z2 : RectElem := ⟨s / N0, -(s ^ 2 - 1 / 4) / N0⟩
    have hz0_step : rectStep 1 ⟨s, -1 / 2⟩ = some z1 := by
      rw [rectStep_eq_rectTailStep_of_floor
        (floor_zero_neg1 _ _ (by linarith) (by linarith) (by norm_num) (by norm_num))
        (by intro h; have := congrArg RectElem.s h; linarith)]
      unfold rectTailStep rectInv rectNorm
      congr 1
      have hN0_eq : s ^ 2 + (1 : ℚ) * (-1 / 2 + 1) ^ 2 = N0 := by simp only [N0]; ring
      refine RectElem.ext ?_ ?_ <;> (simp only [z1]; push_cast; rw [hN0_eq]; try ring)
    have hz1_step : rectStep 1 z1 = some z2 := by
      have hs1_0 : 0 ≤ z1.s := div_nonneg (by linarith) (le_of_lt hN0_pos)
      have hs1_1 : z1.s < 1 := (div_lt_one hN0_pos).mpr hN0_gt_s
      have ht1_0 : -1 ≤ z1.t := by
        change -1 ≤ -(1 / 2) / N0
        rw [le_div_iff₀ hN0_pos]; linarith
      have ht1_1 : z1.t < 0 := by
        change -(1 / 2) / N0 < 0
        rw [div_lt_iff₀ hN0_pos]; linarith
      rw [rectStep_eq_rectTailStep_of_floor (floor_zero_neg1 _ _ hs1_0 hs1_1 ht1_0 ht1_1)
        (by intro h; have := congrArg RectElem.s h; simp only [z1] at this; have := div_pos (by linarith : (0 : ℚ) < s) hN0_pos; linarith)]
      unfold rectTailStep rectInv rectNorm
      congr 1
      have hN1 : (s / N0) ^ 2 + (1 : ℚ) * (-(1 / 2) / N0 + 1) ^ 2 = 1 := by
        field_simp [hN0_ne]
        simp only [N0]
        ring
      refine RectElem.ext ?_ ?_
      · simp only [z1, z2]; push_cast; rw [hN1]; ring
      · simp only [z1, z2]; push_cast; rw [hN1]; field_simp [hN0_ne]; simp only [N0]; try ring
    have hz2_step : rectStep 1 z2 = some ⟨s, -1 / 2⟩ := by
      have hs2_0 : 0 ≤ z2.s := div_nonneg (by linarith) (le_of_lt hN0_pos)
      have hs2_1 : z2.s < 1 := (div_lt_one hN0_pos).mpr hN0_gt_s
      have ht2_0 : -1 ≤ z2.t := by
        change -1 ≤ -(s ^ 2 - 1 / 4) / N0
        rw [le_div_iff₀ hN0_pos]; simp only [N0]; linarith
      have ht2_1 : z2.t < 0 := by
        change -(s ^ 2 - 1 / 4) / N0 < 0
        rw [div_lt_iff₀ hN0_pos]; nlinarith
      rw [rectStep_eq_rectTailStep_of_floor (floor_zero_neg1 _ _ hs2_0 hs2_1 ht2_0 ht2_1)
        (by intro h; have := congrArg RectElem.s h; simp only [z2] at this; have := div_pos (by linarith : (0 : ℚ) < s) hN0_pos; linarith)]
      unfold rectTailStep rectInv rectNorm
      congr 1
      have hN2 : (s / N0) ^ 2 + (1 : ℚ) * (-(s ^ 2 - 1 / 4) / N0 + 1) ^ 2 = 1 / N0 := by
        field_simp [hN0_ne]
        simp only [N0]
        ring
      refine RectElem.ext ?_ ?_
      · simp only [z2]; push_cast; rw [hN2]; field_simp [hN0_ne]
      · simp only [z2]; push_cast; rw [hN2]; field_simp [hN0_ne]; simp only [N0]; try ring
    have horb1 : rectOrbit 1 ⟨s, -1 / 2⟩ 1 = some z1 :=
      rectOrbit_succ_of_step (rectOrbit.eq_1 _ _) hz0_step
    have horb2 : rectOrbit 1 ⟨s, -1 / 2⟩ 2 = some z2 := rectOrbit_succ_of_step horb1 hz1_step
    have horb3 : rectOrbit 1 ⟨s, -1 / 2⟩ 3 = some ⟨s, -1 / 2⟩ :=
      rectOrbit_succ_of_step horb2 hz2_step
    have hs_lt_z1 : s < z1.s := by
      change s < s / N0
      rw [lt_div_iff₀ hN0_pos]; nlinarith
    refine ⟨horb3, ?_, ?_⟩
    · rw [horb1]
      intro h
      have := congrArg RectElem.s (Option.some.inj h)
      linarith
    · intro s' hs'1 hs'2 hne k hk
      interval_cases k
      · intro h
        rw [rectOrbit.eq_1] at h
        exact hne (congrArg RectElem.s (Option.some.inj h)).symm
      · rw [horb1]
        intro h
        have ht := congrArg RectElem.t (Option.some.inj h)
        change -(1 / 2) / N0 = -1 / 2 at ht
        field_simp [hN0_ne] at ht
        linarith
      · rw [horb2]
        intro h
        have ht := congrArg RectElem.t (Option.some.inj h)
        change -(s ^ 2 - 1 / 4) / N0 = -1 / 2 at ht
        field_simp [hN0_ne] at ht
        simp only [N0] at ht
        nlinarith
  · -- Infinite family d = 2
    intro s hs1 hs2
    have h2_step : ∀ u : ℚ, 1 / 2 < u → u < 1 →
        rectOrbit 2 ⟨u, -1 / 2⟩ 1 = some ⟨u / (u ^ 2 + 1 / 2), -(1 / 2) / (u ^ 2 + 1 / 2)⟩ ∧
        rectOrbit 2 ⟨u, -1 / 2⟩ 2 = some ⟨1 / (2 * u), -1 / 2⟩ := by
      intro u hu1 hu2
      set M : ℚ := u ^ 2 + 1 / 2 with hMdef
      have hM_pos : 0 < M := by rw [hMdef]; positivity
      have hM_ne : M ≠ 0 := ne_of_gt hM_pos
      have hM_gt_u : u < M := by rw [hMdef]; nlinarith [sq_nonneg (u - 1 / 2)]
      have hM_gt_half : 1 / 2 < M := by nlinarith
      have hu_ne : u ≠ 0 := by linarith
      have hs0 : rectStep 2 ⟨u, -1 / 2⟩ = some ⟨u / M, -(1 / 2) / M⟩ := by
        rw [rectStep_eq_rectTailStep_of_floor
          (floor_zero_neg1 _ _ (by linarith) (by linarith) (by norm_num) (by norm_num))
          (by intro h; have := congrArg RectElem.s h; linarith)]
        unfold rectTailStep rectInv rectNorm
        congr 1
        have hM_eq : u ^ 2 + (2 : ℚ) * (-1 / 2 + 1) ^ 2 = M := by simp only [M]; ring
        refine RectElem.ext ?_ ?_ <;> (push_cast; rw [hM_eq]; try ring)
      have hs1 : rectStep 2 ⟨u / M, -(1 / 2) / M⟩ = some ⟨1 / (2 * u), -1 / 2⟩ := by
        have ha0 : 0 ≤ u / M := div_nonneg (by linarith) (le_of_lt hM_pos)
        have ha1 : u / M < 1 := (div_lt_one hM_pos).mpr hM_gt_u
        have hb0 : -1 ≤ -(1 / 2) / M := by rw [le_div_iff₀ hM_pos]; linarith
        have hb1 : -(1 / 2) / M < 0 := by rw [div_lt_iff₀ hM_pos]; linarith
        rw [rectStep_eq_rectTailStep_of_floor (floor_zero_neg1 _ _ ha0 ha1 hb0 hb1)
          (by intro h; have := congrArg RectElem.s h; have := div_pos (by linarith : (0 : ℚ) < u) hM_pos; linarith)]
        unfold rectTailStep rectInv rectNorm
        congr 1
        have hN1 : (u / M) ^ 2 + (2 : ℚ) * (-(1 / 2) / M + 1) ^ 2 = 2 * u ^ 2 / M := by
          field_simp [hM_ne]; simp only [M]; ring
        refine RectElem.ext ?_ ?_
        · push_cast; rw [hN1]; field_simp [hM_ne, hu_ne]; try ring
        · push_cast; rw [hN1]; field_simp [hM_ne, hu_ne]; simp only [M]; try ring
      have ho1 := rectOrbit_succ_of_step (rectOrbit.eq_1 2 ⟨u, -1 / 2⟩) hs0
      exact ⟨ho1, rectOrbit_succ_of_step ho1 hs1⟩
    have hA := h2_step s (by linarith) hs2
    have hinv_lo : 1 / 2 < 1 / (2 * s) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hinv_hi : 1 / (2 * s) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    have hB := h2_step (1 / (2 * s)) hinv_lo hinv_hi
    have horb2 : rectOrbit 2 ⟨s, -1 / 2⟩ 2 = some ⟨1 / (2 * s), -1 / 2⟩ := hA.2
    have horb3 : rectOrbit 2 ⟨s, -1 / 2⟩ 3 =
        some ⟨(1 / (2 * s)) / ((1 / (2 * s)) ^ 2 + 1 / 2), -(1 / 2) / ((1 / (2 * s)) ^ 2 + 1 / 2)⟩ := by
      have := rectOrbit_add 2 ⟨s, -1 / 2⟩ 2 1
      rw [horb2] at this
      simpa using this.trans hB.1
    have horb4 : rectOrbit 2 ⟨s, -1 / 2⟩ 4 = some ⟨s, -1 / 2⟩ := by
      have := rectOrbit_add 2 ⟨s, -1 / 2⟩ 2 2
      rw [horb2] at this
      have hback : (1 : ℚ) / (2 * (1 / (2 * s))) = s := by
        have hs0 : s ≠ 0 := by linarith
        field_simp [hs0]
      have h4 := this.trans hB.2
      rw [hback] at h4
      exact h4
    have hinv_lt_34 : 1 / (2 * s) < 3 / 4 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    refine ⟨horb4, ?_, ?_⟩
    · rw [horb2]
      intro h
      have := congrArg RectElem.s (Option.some.inj h)
      linarith
    · intro s' hs'1 hs'2 hne k hk
      interval_cases k
      · intro h
        rw [rectOrbit.eq_1] at h
        exact hne (congrArg RectElem.s (Option.some.inj h)).symm
      · rw [hA.1]
        intro h
        have ht := congrArg RectElem.t (Option.some.inj h)
        have hM_ne : s ^ 2 + 1 / 2 ≠ 0 := by nlinarith
        field_simp [hM_ne] at ht
        nlinarith
      · rw [horb2]
        intro h
        have hs_eq := congrArg RectElem.s (Option.some.inj h)
        linarith
      · rw [horb3]
        intro h
        have ht := congrArg RectElem.t (Option.some.inj h)
        have hM_ne : (1 / (2 * s)) ^ 2 + 1 / 2 ≠ 0 := by positivity
        rw [div_eq_iff hM_ne] at ht
        have hs0 : s ≠ 0 := by linarith
        have hsq : (1 / (2 * s)) ^ 2 = 1 / 2 := by linarith
        exact not_rat_sq_eq_two (1 / s) (by linear_combination 4 * hsq)
  · -- Infinite family d = 3
    intro s hs1 hs2
    have h3_step : ∀ u : ℚ, 1 / 4 < u → u < 1 →
        rectOrbit 3 ⟨u, -1 / 2⟩ 1 = some ⟨u / (u ^ 2 + 3 / 4), -(1 / 2) / (u ^ 2 + 3 / 4)⟩ ∧
        rectOrbit 3 ⟨u, -1 / 2⟩ 2 = some ⟨u / (3 * u ^ 2 + 1 / 4), -(u ^ 2 + 1 / 4) / (3 * u ^ 2 + 1 / 4)⟩ ∧
        rectOrbit 3 ⟨u, -1 / 2⟩ 3 = some ⟨1 / (4 * u), -1 / 2⟩ := by
      intro u hu1 hu2
      set M0 : ℚ := u ^ 2 + 3 / 4 with hM0def
      set M1 : ℚ := 3 * u ^ 2 + 1 / 4 with hM1def
      have hM0_pos : 0 < M0 := by rw [hM0def]; positivity
      have hM1_pos : 0 < M1 := by rw [hM1def]; positivity
      have hM0_ne : M0 ≠ 0 := ne_of_gt hM0_pos
      have hM1_ne : M1 ≠ 0 := ne_of_gt hM1_pos
      have hu_ne : u ≠ 0 := by linarith
      have hs0 : rectStep 3 ⟨u, -1 / 2⟩ = some ⟨u / M0, -(1 / 2) / M0⟩ := by
        rw [rectStep_eq_rectTailStep_of_floor
          (floor_zero_neg1 _ _ (by linarith) (by linarith) (by norm_num) (by norm_num))
          (by intro h; have := congrArg RectElem.s h; linarith)]
        unfold rectTailStep rectInv rectNorm
        congr 1
        have hM0_eq : u ^ 2 + (3 : ℚ) * (-1 / 2 + 1) ^ 2 = M0 := by simp only [M0]; ring
        refine RectElem.ext ?_ ?_ <;> (push_cast; rw [hM0_eq]; try ring)
      have hs1 : rectStep 3 ⟨u / M0, -(1 / 2) / M0⟩ = some ⟨u / M1, -(u ^ 2 + 1 / 4) / M1⟩ := by
        have ha0 : 0 ≤ u / M0 := div_nonneg (by linarith) (le_of_lt hM0_pos)
        have ha1 : u / M0 < 1 := (div_lt_one hM0_pos).mpr (by simp only [M0]; nlinarith [sq_nonneg (u - 1 / 2)])
        have hb0 : -1 ≤ -(1 / 2) / M0 := by rw [le_div_iff₀ hM0_pos]; simp only [M0]; nlinarith
        have hb1 : -(1 / 2) / M0 < 0 := by rw [div_lt_iff₀ hM0_pos]; linarith
        rw [rectStep_eq_rectTailStep_of_floor (floor_zero_neg1 _ _ ha0 ha1 hb0 hb1)
          (by intro h; have := congrArg RectElem.s h; have := div_pos (by linarith : (0 : ℚ) < u) hM0_pos; linarith)]
        unfold rectTailStep rectInv rectNorm
        congr 1
        have hN1 : (u / M0) ^ 2 + (3 : ℚ) * (-(1 / 2) / M0 + 1) ^ 2 = M1 / M0 := by
          field_simp [hM0_ne]; simp only [M0, M1]; ring
        refine RectElem.ext ?_ ?_
        · push_cast; rw [hN1]; field_simp [hM0_ne, hM1_ne]; try ring
        · push_cast; rw [hN1]; field_simp [hM0_ne, hM1_ne]; simp only [M0, M1]; try ring
      have hs2 : rectStep 3 ⟨u / M1, -(u ^ 2 + 1 / 4) / M1⟩ = some ⟨1 / (4 * u), -1 / 2⟩ := by
        have ha0 : 0 ≤ u / M1 := div_nonneg (by linarith) (le_of_lt hM1_pos)
        have ha1 : u / M1 < 1 := (div_lt_one hM1_pos).mpr (by
          simp only [M1]; nlinarith [sq_nonneg (u - 1 / 2)])
        have hb0 : -1 ≤ -(u ^ 2 + 1 / 4) / M1 := by
          rw [le_div_iff₀ hM1_pos]; simp only [M1]; nlinarith
        have hb1 : -(u ^ 2 + 1 / 4) / M1 < 0 := by
          rw [div_lt_iff₀ hM1_pos]; nlinarith
        rw [rectStep_eq_rectTailStep_of_floor (floor_zero_neg1 _ _ ha0 ha1 hb0 hb1)
          (by intro h; have := congrArg RectElem.s h; have := div_pos (by linarith : (0 : ℚ) < u) hM1_pos; linarith)]
        unfold rectTailStep rectInv rectNorm
        congr 1
        have hN2 : (u / M1) ^ 2 + (3 : ℚ) * (-(u ^ 2 + 1 / 4) / M1 + 1) ^ 2 = 4 * u ^ 2 / M1 := by
          field_simp [hM1_ne]; simp only [M1]; ring
        refine RectElem.ext ?_ ?_
        · push_cast; rw [hN2]; field_simp [hM1_ne, hu_ne]; try ring
        · push_cast; rw [hN2]; field_simp [hM1_ne, hu_ne]; simp only [M1]; try ring
      have ho1 := rectOrbit_succ_of_step (rectOrbit.eq_1 3 ⟨u, -1 / 2⟩) hs0
      have ho2 := rectOrbit_succ_of_step ho1 hs1
      exact ⟨ho1, ho2, rectOrbit_succ_of_step ho2 hs2⟩
    have hA := h3_step s (by linarith) hs2
    have hinv_lo : 1 / 4 < 1 / (4 * s) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hinv_hi : 1 / (4 * s) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hB := h3_step (1 / (4 * s)) hinv_lo (by linarith)
    have horb3 : rectOrbit 3 ⟨s, -1 / 2⟩ 3 = some ⟨1 / (4 * s), -1 / 2⟩ := hA.2.2
    have horb4 : rectOrbit 3 ⟨s, -1 / 2⟩ 4 =
        some ⟨(1 / (4 * s)) / ((1 / (4 * s)) ^ 2 + 3 / 4), -(1 / 2) / ((1 / (4 * s)) ^ 2 + 3 / 4)⟩ := by
      have := rectOrbit_add 3 ⟨s, -1 / 2⟩ 3 1
      rw [horb3] at this; simpa using this.trans hB.1
    have horb5 : rectOrbit 3 ⟨s, -1 / 2⟩ 5 =
        some ⟨(1 / (4 * s)) / (3 * (1 / (4 * s)) ^ 2 + 1 / 4),
              -((1 / (4 * s)) ^ 2 + 1 / 4) / (3 * (1 / (4 * s)) ^ 2 + 1 / 4)⟩ := by
      have := rectOrbit_add 3 ⟨s, -1 / 2⟩ 3 2
      rw [horb3] at this; simpa using this.trans hB.2.1
    have horb6 : rectOrbit 3 ⟨s, -1 / 2⟩ 6 = some ⟨s, -1 / 2⟩ := by
      have := rectOrbit_add 3 ⟨s, -1 / 2⟩ 3 3
      rw [horb3] at this
      have hback : (1 : ℚ) / (4 * (1 / (4 * s))) = s := by
        have hs0 : s ≠ 0 := by linarith
        field_simp [hs0]
      have h6 := this.trans hB.2.2
      rw [hback] at h6
      exact h6
    refine ⟨horb6, ?_, ?_, ?_⟩
    · rw [hA.2.1]
      intro h
      have hs_eq := congrArg RectElem.s (Option.some.inj h)
      have hM1_gt1 : 1 < 3 * s ^ 2 + 1 / 4 := by nlinarith
      have hlt : s / (3 * s ^ 2 + 1 / 4) < s :=
        (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
      linarith
    · rw [horb3]
      intro h
      have hs_eq := congrArg RectElem.s (Option.some.inj h)
      linarith
    · intro s' hs'1 hs'2 hne k hk
      interval_cases k
      · intro h
        rw [rectOrbit.eq_1] at h
        exact hne (congrArg RectElem.s (Option.some.inj h)).symm
      · rw [hA.1]
        intro h
        have ht := congrArg RectElem.t (Option.some.inj h)
        have hM0_ne : s ^ 2 + 3 / 4 ≠ 0 := by nlinarith
        field_simp [hM0_ne] at ht
        nlinarith
      · rw [hA.2.1]
        intro h
        have ht := congrArg RectElem.t (Option.some.inj h)
        have hM1_ne : 3 * s ^ 2 + 1 / 4 ≠ 0 := by nlinarith
        field_simp [hM1_ne] at ht
        nlinarith
      · rw [horb3]
        intro h
        have hs_eq := congrArg RectElem.s (Option.some.inj h)
        linarith
      · rw [horb4]
        intro h
        have ht := congrArg RectElem.t (Option.some.inj h)
        have hM0_ne : (1 / (4 * s)) ^ 2 + 3 / 4 ≠ 0 := by positivity
        field_simp [hM0_ne] at ht
        nlinarith
      · rw [horb5]
        intro h
        have ht := congrArg RectElem.t (Option.some.inj h)
        have hM1_ne : 3 * (1 / (4 * s)) ^ 2 + 1 / 4 ≠ 0 := by positivity
        field_simp [hM1_ne] at ht
        nlinarith

/-! ## Parabolic Case `d = 4` (`τ = 2 i`, Fixed Point `-i = ⟨0, -1/2⟩`) -/

lemma rectToComplex_d4 (z : RectElem) :
    rectToComplex 4 z = (z.s : ℂ) + 2 * (z.t : ℂ) * Complex.I := by
  unfold rectToComplex
  have hsq4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsq4]
  push_cast
  ring

lemma rectToComplex_parabolicPoint {u : RectElem} (hu : u ≠ ⟨0, 0⟩) :
    rectToComplex 4 (parabolicPoint u) = -Complex.I + (rectToComplex 4 u)⁻¹ := by
  have hinv := rectToComplex_rectInv (d := 4) (by omega) hu
  unfold parabolicPoint
  rw [rectToComplex_d4, ← hinv, rectToComplex_d4]
  unfold rectInv
  push_cast
  ring

lemma rectTailStep_parabolicPoint {u : RectElem} (hu : u ≠ ⟨0, 0⟩) (hu' : u ≠ ⟨0, 1 / 2⟩) :
    rectTailStep 4 (parabolicPoint u) = parabolicPoint ⟨u.s, u.t - 1 / 2⟩ := by
  have hz_ne : parabolicPoint u ≠ ⟨0, -1⟩ := by
    intro heq
    have hc := congrArg (rectToComplex 4) heq
    rw [rectToComplex_parabolicPoint hu, rectToComplex_d4 ⟨0, -1⟩] at hc
    have hcu : rectToComplex 4 u ≠ 0 := rectToComplex_ne_zero (by omega) hu
    have h1 : (rectToComplex 4 u)⁻¹ = -Complex.I := by
      have : -Complex.I + (rectToComplex 4 u)⁻¹ = -2 * Complex.I := by
        rw [hc]; push_cast; try ring
      linear_combination this
    have h2 : rectToComplex 4 u = Complex.I := by
      have := congrArg Inv.inv h1
      rw [inv_inv] at this
      rw [this]
      field_simp [Complex.I_ne_zero]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -hI2
    apply hu'
    apply rectToComplex_inj (d := 4) (by omega)
    rw [h2, rectToComplex_d4]
    push_cast
    ring
  have hu'_ne0 : (⟨u.s, u.t - 1 / 2⟩ : RectElem) ≠ ⟨0, 0⟩ := by
    intro h
    have h1 := congrArg RectElem.s h
    have h2 := congrArg RectElem.t h
    dsimp only at h1 h2
    exact hu' (RectElem.ext (by dsimp only; linarith) (by dsimp only; linarith))
  apply rectToComplex_inj (d := 4) (by omega)
  rw [rectToComplex_rectTailStep (by omega) hz_ne, rectToComplex_parabolicPoint hu,
      rectToComplex_parabolicPoint hu'_ne0]
  have hsq4 : (Real.sqrt ((4 : ℕ) : ℝ) : ℂ) = 2 := by
    have : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
      rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [this]
    norm_num
  rw [hsq4]
  have hcu : rectToComplex 4 u ≠ 0 := rectToComplex_ne_zero (by omega) hu
  have hcu' : rectToComplex 4 ⟨u.s, u.t - 1 / 2⟩ = rectToComplex 4 u - Complex.I := by
    rw [rectToComplex_d4, rectToComplex_d4]
    push_cast
    ring
  rw [hcu']
  have hcu_sub : rectToComplex 4 u - Complex.I ≠ 0 := by
    rw [← hcu']
    exact rectToComplex_ne_zero (by omega) hu'_ne0
  have hden_eq : -Complex.I + (rectToComplex 4 u)⁻¹ + 2 * Complex.I =
      (Complex.I * rectToComplex 4 u + 1) / rectToComplex 4 u := by
    rw [eq_div_iff hcu, add_mul, add_mul, inv_mul_cancel₀ hcu]
    ring
  have hnum_ne : Complex.I * rectToComplex 4 u + 1 ≠ 0 := by
    intro h0
    apply hcu_sub
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -Complex.I * h0 + rectToComplex 4 u * hI2
  rw [hden_eq, inv_div]
  have hrhs : -Complex.I + (rectToComplex 4 u - Complex.I)⁻¹ =
      rectToComplex 4 u / (Complex.I * rectToComplex 4 u + 1) := by
    rw [eq_div_iff hnum_ne, add_mul]
    have hmul : (rectToComplex 4 u - Complex.I)⁻¹ * (Complex.I * rectToComplex 4 u + 1) = Complex.I := by
      rw [inv_mul_eq_iff_eq_mul₀ hcu_sub]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination hI2
    rw [hmul]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -rectToComplex 4 u * hI2
  exact hrhs.symm

/-- Forward invariance of the parabolic half-strip `u.s ≥ 0 ∧ u.t < -1/2` (`Re u ≥ 0 ∧ Im u < -1`):
every point `parabolicPoint u = -i + 1/u` in this half-strip has digit `-2i = (0, -1)` and
maps under `rectStep 4` to `parabolicPoint ⟨u.s, u.t - 1/2⟩`, which remains in the half-strip. -/
theorem rect_parabolic_half_strip_invariant (u : RectElem) (hs : 0 ≤ u.s) (ht : u.t < -1 / 2) :
    rectFloor (parabolicPoint u) = (0, -1) ∧
    rectStep 4 (parabolicPoint u) = some (parabolicPoint ⟨u.s, u.t - 1 / 2⟩) ∧
    0 ≤ (⟨u.s, u.t - 1 / 2⟩ : RectElem).s ∧
    (⟨u.s, u.t - 1 / 2⟩ : RectElem).t < -1 / 2 := by
  have hu : u ≠ ⟨0, 0⟩ := by
    intro h
    have := congrArg RectElem.t h
    linarith
  have hu' : u ≠ ⟨0, 1 / 2⟩ := by
    intro h
    have := congrArg RectElem.t h
    linarith
  have hN_gt1 : 1 < rectNorm 4 u := by
    unfold rectNorm
    push_cast
    have h1 : 0 ≤ u.s ^ 2 := sq_nonneg u.s
    nlinarith
  have hN_pos : 0 < rectNorm 4 u := by linarith
  have hws0 : 0 ≤ (parabolicPoint u).s := div_nonneg hs (le_of_lt hN_pos)
  have hws1 : (parabolicPoint u).s < 1 := by
    unfold parabolicPoint
    rw [div_lt_one hN_pos]
    unfold rectNorm
    push_cast
    have hsq : 0 ≤ (u.s - 1 / 2) ^ 2 := sq_nonneg _
    nlinarith
  have hwt_gt : -1 / 2 < (parabolicPoint u).t := by
    unfold parabolicPoint
    have : 0 < -u.t / rectNorm 4 u := div_pos (by linarith) hN_pos
    linarith [neg_div (rectNorm 4 u) u.t]
  have hwt_lt : (parabolicPoint u).t < 0 := by
    unfold parabolicPoint
    have hlt : -u.t / rectNorm 4 u < 1 / 2 := by
      rw [div_lt_iff₀ hN_pos]
      unfold rectNorm
      have hsq : 0 ≤ u.s ^ 2 := sq_nonneg u.s
      nlinarith
    linarith [neg_div (rectNorm 4 u) u.t]
  have hfl : rectFloor (parabolicPoint u) = (0, -1) := by
    unfold rectFloor
    refine Prod.ext ?_ ?_
    · rw [Int.floor_eq_iff]; norm_num; exact ⟨hws0, hws1⟩
    · rw [Int.floor_eq_iff]; norm_num; exact ⟨by linarith, hwt_lt⟩
  have hne : parabolicPoint u ≠ ⟨0, -1⟩ := by
    intro h
    have := congrArg RectElem.t h
    linarith
  refine ⟨hfl, ?_, hs, by linarith⟩
  rw [rectStep_eq_rectTailStep_of_floor hfl hne, rectTailStep_parabolicPoint hu hu']

/-- Complete parabolic trichotomy for `d = 4`: every `z ∈ ℚ(√(-4))` either
(1) terminates in `ℤ[2 i]`,
(2) enters the fixed point `-i = ⟨0, -1/2⟩`, or
(3) enters the invariant half-strip `u.s ≥ 0 ∧ u.t < -1/2` with explicit non-repeating tail
`z_{K+n} = -i + 1 / (u - n i)` converging in `ℂ` to `-i`. -/
theorem rect_parabolic_d4_dichotomy (z : RectElem) :
    RectTerminates 4 z ∨
    (∃ N : ℕ, ∀ n ≥ N, rectOrbit 4 z n = some ⟨0, -1 / 2⟩) ∨
    (∃ K : ℕ, ∃ u : RectElem,
      0 ≤ u.s ∧ u.t < -1 / 2 ∧
      (∀ n : ℕ, rectOrbit 4 z (K + n) = some (parabolicPoint ⟨u.s, u.t - (n : ℚ) / 2⟩)) ∧
      (∀ m n : ℕ, m ≠ n → rectOrbit 4 z (K + m) ≠ rectOrbit 4 z (K + n)) ∧
      Filter.Tendsto
        (fun n => rectToComplex 4 ((rectOrbit 4 z (K + n)).getD ⟨0, 0⟩))
        Filter.atTop (nhds (-Complex.I))) := by
  rcases rect_eventually_constant_digit 4 (by omega) z with hterm | ⟨N, htail⟩
  · exact Or.inl hterm
  · right
    rcases htail N le_rfl with ⟨w0, hw0, hflw0⟩
    have hit := rectOrbit_tail_iterate hw0 htail
    by_cases hfix : w0 = ⟨0, -1 / 2⟩
    · left
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      have hfix_step : rectTailStep 4 ⟨0, -1 / 2⟩ = ⟨0, -1 / 2⟩ := by
        unfold rectTailStep rectInv rectNorm; apply RectElem.ext <;> norm_num
      have hiter : (rectTailStep 4)^[k] w0 = ⟨0, -1 / 2⟩ := by
        rw [hfix]
        clear hn
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih, hfix_step]
      rw [(hit k).1, hiter]
    · right
      -- Put u0 = 1 / (w0 + i)
      have hw0_shift : (⟨w0.s, w0.t + 1 / 2⟩ : RectElem) ≠ ⟨0, 0⟩ := by
        intro h
        have h1 := congrArg RectElem.s h
        have h2 := congrArg RectElem.t h
        dsimp only at h1 h2
        exact hfix (RectElem.ext (by dsimp only; linarith) (by dsimp only; linarith))
      set u0 : RectElem := rectInv 4 ⟨w0.s, w0.t + 1 / 2⟩
      have hu0_ne0 : u0 ≠ ⟨0, 0⟩ := by
        intro h
        have := congrArg (rectInv 4) h
        rw [rectInv_inv (by omega) hw0_shift] at this
        simp [rectInv, rectNorm] at this
        apply hw0_shift
        rw [RectElem.mk.injEq]
        exact ⟨this.1, by linarith [this.2]⟩
      have hw0_eq : w0 = parabolicPoint u0 := by
        have hinv := rectInv_inv (d := 4) (by omega) hw0_shift
        change rectInv 4 u0 = ⟨w0.s, w0.t + 1 / 2⟩ at hinv
        have hs := congrArg RectElem.s hinv
        have ht := congrArg RectElem.t hinv
        unfold rectInv at hs ht
        dsimp only at hs ht
        unfold parabolicPoint
        refine RectElem.ext hs.symm ?_
        dsimp only
        rw [neg_div] at ht
        linarith
      -- Show (rectTailStep 4)^[k] w0 = parabolicPoint ⟨u0.s, u0.t - k/2⟩ for all k
      have hform : ∀ k : ℕ,
          (⟨u0.s, u0.t - (k : ℚ) / 2⟩ : RectElem) ≠ ⟨0, 0⟩ ∧
          (rectTailStep 4)^[k] w0 = parabolicPoint ⟨u0.s, u0.t - (k : ℚ) / 2⟩ := by
        intro k
        induction k with
        | zero =>
          refine ⟨by simp only [Nat.cast_zero, zero_div, sub_zero]; exact hu0_ne0, ?_⟩
          simpa using hw0_eq
        | succ k ih =>
          rcases ih with ⟨huk_ne0, hk_eq⟩
          have huk_ne_half : (⟨u0.s, u0.t - (k : ℚ) / 2⟩ : RectElem) ≠ ⟨0, 1 / 2⟩ := by
            intro h
            have hw_pole : (rectTailStep 4)^[k] w0 = ⟨0, -1⟩ := by
              rw [hk_eq, h]
              unfold parabolicPoint rectNorm
              apply RectElem.ext <;> norm_num
            exact (hit k).2.1 hw_pole
          have hstep := rectTailStep_parabolicPoint huk_ne0 huk_ne_half
          have hsub : (⟨u0.s, u0.t - (k : ℚ) / 2 - 1 / 2⟩ : RectElem) =
              ⟨u0.s, u0.t - ((k + 1 : ℕ) : ℚ) / 2⟩ := by
            refine RectElem.ext rfl ?_
            push_cast
            ring
          have hnext_ne0 : (⟨u0.s, u0.t - ((k + 1 : ℕ) : ℚ) / 2⟩ : RectElem) ≠ ⟨0, 0⟩ := by
            rw [← hsub]
            intro h
            have h1 := congrArg RectElem.s h
            have h2 := congrArg RectElem.t h
            dsimp only at h1 h2
            exact huk_ne_half (RectElem.ext (by dsimp only; linarith) (by dsimp only; linarith))
          refine ⟨hnext_ne0, ?_⟩
          rw [Function.iterate_succ_apply', hk_eq, hstep, hsub]
      -- Since ⌊w0.s⌋ = 0, w0.s ≥ 0, hence u0.s ≥ 0
      have hw0_s_nonneg : 0 ≤ w0.s := by
        have hfls : ⌊w0.s⌋ = 0 := congrArg Prod.fst hflw0
        have := Int.floor_le w0.s
        rw [hfls] at this
        simpa using this
      have hu0_s_nonneg : 0 ≤ u0.s := by
        unfold u0 rectInv
        exact div_nonneg hw0_s_nonneg (le_of_lt (rectNorm_pos (by omega) hw0_shift))
      -- Choose k0 large enough so u0.t - k0 / 2 < -1 / 2
      obtain ⟨k0, hk0⟩ := exists_nat_gt (2 * u0.t + 1)
      set u : RectElem := ⟨u0.s, u0.t - (k0 : ℚ) / 2⟩
      have hu_t : u.t < -1 / 2 := by
        change u0.t - (k0 : ℚ) / 2 < -1 / 2
        linarith
      refine ⟨N + k0, u, hu0_s_nonneg, hu_t, ?_, ?_, ?_⟩
      · intro n
        have heq := (hit (k0 + n)).1
        rw [(hform (k0 + n)).2] at heq
        have hrew : (⟨u0.s, u0.t - ((k0 + n : ℕ) : ℚ) / 2⟩ : RectElem) =
            ⟨u.s, u.t - (n : ℚ) / 2⟩ := by
          refine RectElem.ext rfl ?_
          change u0.t - ((k0 + n : ℕ) : ℚ) / 2 = u0.t - (k0 : ℚ) / 2 - (n : ℚ) / 2
          push_cast
          ring
        rw [hrew] at heq
        simpa [Nat.add_assoc] using heq
      · intro m n hmn heq
        have hm := (hit (k0 + m)).1
        have hn := (hit (k0 + n)).1
        rw [(hform (k0 + m)).2] at hm
        rw [(hform (k0 + n)).2] at hn
        simp only [Nat.add_assoc] at heq
        rw [hm, hn] at heq
        have hpt := Option.some.inj heq
        have hc := congrArg (rectToComplex 4) hpt
        rw [rectToComplex_parabolicPoint (hform (k0 + m)).1,
            rectToComplex_parabolicPoint (hform (k0 + n)).1] at hc
        have hinv_eq : (rectToComplex 4 ⟨u0.s, u0.t - ((k0 + m : ℕ) : ℚ) / 2⟩)⁻¹ =
            (rectToComplex 4 ⟨u0.s, u0.t - ((k0 + n : ℕ) : ℚ) / 2⟩)⁻¹ := by
          linear_combination hc
        have hce : rectToComplex 4 ⟨u0.s, u0.t - ((k0 + m : ℕ) : ℚ) / 2⟩ =
            rectToComplex 4 ⟨u0.s, u0.t - ((k0 + n : ℕ) : ℚ) / 2⟩ := by
          have := congrArg Inv.inv hinv_eq
          simpa using this
        have hre := rectToComplex_inj (d := 4) (by omega) hce
        have ht_eq := congrArg RectElem.t hre
        have hmn_q : ((k0 + m : ℕ) : ℚ) = ((k0 + n : ℕ) : ℚ) := by linarith
        have hmn_nat : k0 + m = k0 + n := by exact_mod_cast hmn_q
        exact hmn (by omega)
      · rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
        refine ⟨M, fun n hn => ?_⟩
        have horb_n := (hit (k0 + n)).1
        rw [(hform (k0 + n)).2] at horb_n
        have hrew : (⟨u0.s, u0.t - ((k0 + n : ℕ) : ℚ) / 2⟩ : RectElem) =
            ⟨u.s, u.t - (n : ℚ) / 2⟩ := by
          refine RectElem.ext rfl ?_
          change u0.t - ((k0 + n : ℕ) : ℚ) / 2 = u0.t - (k0 : ℚ) / 2 - (n : ℚ) / 2
          push_cast
          ring
        have hun_ne : (⟨u.s, u.t - (n : ℚ) / 2⟩ : RectElem) ≠ ⟨0, 0⟩ := by
          rw [← hrew]; exact (hform (k0 + n)).1
        have hget : (rectOrbit 4 z (N + k0 + n)).getD ⟨0, 0⟩ =
            parabolicPoint ⟨u.s, u.t - (n : ℚ) / 2⟩ := by
          rw [Nat.add_assoc, horb_n, hrew]
          rfl
        rw [hget, dist_eq_norm, rectToComplex_parabolicPoint hun_ne]
        have hdiff : -Complex.I + (rectToComplex 4 ⟨u.s, u.t - (n : ℚ) / 2⟩)⁻¹ - -Complex.I =
            (rectToComplex 4 ⟨u.s, u.t - (n : ℚ) / 2⟩)⁻¹ := by ring
        rw [hdiff, norm_inv]
        have him_ge : (n : ℝ) + 1 ≤ ‖rectToComplex 4 ⟨u.s, u.t - (n : ℚ) / 2⟩‖ := by
          have habs : |(rectToComplex 4 ⟨u.s, u.t - (n : ℚ) / 2⟩).im| ≤
              ‖rectToComplex 4 ⟨u.s, u.t - (n : ℚ) / 2⟩‖ := Complex.abs_im_le_norm _
          have him_val : (rectToComplex 4 ⟨u.s, u.t - (n : ℚ) / 2⟩).im =
              2 * (u.t : ℝ) - (n : ℝ) := by
            have hform' : rectToComplex 4 ⟨u.s, u.t - (n : ℚ) / 2⟩ =
                ((u.s : ℝ) : ℂ) + ((2 * (u.t : ℝ) - (n : ℝ) : ℝ) : ℂ) * Complex.I := by
              rw [rectToComplex_d4]
              push_cast
              ring
            rw [hform', Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
              zero_add]
          have hut_r : (u.t : ℝ) < -1 / 2 := by exact_mod_cast hu_t
          have hneg : 2 * (u.t : ℝ) - (n : ℝ) < -((n : ℝ) + 1) := by linarith
          have h1 : (n : ℝ) + 1 ≤ |2 * (u.t : ℝ) - (n : ℝ)| := by
            rw [abs_of_neg (by linarith)]
            linarith
          linarith [him_val ▸ habs]
        have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hnorm_pos : (0 : ℝ) < ‖rectToComplex 4 ⟨u.s, u.t - (n : ℚ) / 2⟩‖ := lt_of_lt_of_le hn1_pos him_ge
        have hle : ‖rectToComplex 4 ⟨u.s, u.t - (n : ℚ) / 2⟩‖⁻¹ ≤ ((n : ℝ) + 1)⁻¹ :=
          inv_anti₀ hn1_pos him_ge
        have hM_le_n : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hlt_eps : ((n : ℝ) + 1)⁻¹ < ε := by
          rw [inv_lt_comm₀ hn1_pos hε]
          have : 1 / ε < (M : ℝ) := hM
          linarith [one_div ε]
        exact lt_of_le_of_lt hle hlt_eps

/-- Explicit linear-denominator parabolic witness at `d = 4`: starting from `-i/2 = ⟨0, -1/4⟩`,
the `n`-th iterate is `⟨0, -(n + 1) / (2 * (n + 2))⟩`, whose reduced denominator is at most
`2 * (n + 2)` (linear growth, not quadratic). -/
theorem rect_parabolic_linear_denom_witness (n : ℕ) :
    rectOrbit 4 ⟨0, -1 / 4⟩ n = some ⟨0, -((n + 1 : ℚ) / (2 * (n + 2)))⟩ ∧
    (-((n + 1 : ℚ) / (2 * (n + 2)))).den ≤ 2 * (n + 2) := by
  have horb : rectOrbit 4 ⟨0, -1 / 4⟩ n = some ⟨0, -((n + 1 : ℚ) / (2 * (n + 2)))⟩ := by
    induction n with
    | zero =>
      simp only [rectOrbit, Nat.cast_zero, zero_add, Option.some.injEq, RectElem.mk.injEq, true_and]
      norm_num
    | succ n ih =>
      simp only [rectOrbit, ih]
      have hden_pos : (0 : ℚ) < 2 * ((n : ℚ) + 2) := by positivity
      have hden_ne : (2 * ((n : ℚ) + 2)) ≠ 0 := ne_of_gt hden_pos
      have ht0 : -1 ≤ -(((n : ℚ) + 1) / (2 * ((n : ℚ) + 2))) := by
        have : ((n : ℚ) + 1) / (2 * ((n : ℚ) + 2)) ≤ 1 := by
          rw [div_le_one hden_pos]; linarith
        linarith
      have ht1 : -(((n : ℚ) + 1) / (2 * ((n : ℚ) + 2))) < 0 := by
        have : 0 < ((n : ℚ) + 1) / (2 * ((n : ℚ) + 2)) := div_pos (by positivity) hden_pos
        linarith
      have hfl : rectFloor ⟨0, -(((n : ℚ) + 1) / (2 * ((n : ℚ) + 2)))⟩ = (0, -1) := by
        unfold rectFloor
        refine Prod.ext (by simp) ?_
        have hn0 : (0 : ℚ) ≤ n := by positivity
        rw [Int.floor_eq_iff]
        constructor <;> norm_num <;> linarith
      have hne : (⟨0, -(((n : ℚ) + 1) / (2 * ((n : ℚ) + 2)))⟩ : RectElem) ≠ ⟨0, -1⟩ := by
        intro h
        have ht := congrArg RectElem.t h
        field_simp [hden_ne] at ht
        linarith
      rw [rectStep_eq_rectTailStep_of_floor hfl hne]
      have hn3 : ((n : ℚ) + 3) ≠ 0 := by positivity
      have hn12 : ((n : ℚ) + 1 + 2) ≠ 0 := by positivity
      have hsum : -(((n : ℚ) + 1) / (2 * ((n : ℚ) + 2))) + 1 =
          ((n : ℚ) + 3) / (2 * ((n : ℚ) + 2)) := by
        field_simp
        try ring
      unfold rectTailStep rectInv rectNorm
      congr 1
      refine RectElem.ext (by simp) ?_
      dsimp only
      rw [hsum]
      push_cast
      field_simp
      try ring
  refine ⟨horb, ?_⟩
  set q : ℚ := -((n + 1 : ℚ) / (2 * (n + 2)))
  have hcross_q : (q.num : ℚ) * ((2 * (n + 2) : ℕ) : ℚ) = (-(n + 1 : ℤ) : ℚ) * (q.den : ℚ) := by
    have hnd := Rat.num_div_den q
    have hd1 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have hd2 : ((2 * (n + 2) : ℕ) : ℚ) ≠ 0 := by positivity
    have hq_eq : (q.num : ℚ) / (q.den : ℚ) = (-(n + 1 : ℤ) : ℚ) / ((2 * (n + 2) : ℕ) : ℚ) := by
      rw [hnd]
      simp only [q]
      push_cast
      ring
    field_simp [hd1, hd2] at hq_eq
    linarith
  have hcross_z : q.num * (2 * (n + 2) : ℤ) = -(n + 1 : ℤ) * (q.den : ℤ) := by
    exact_mod_cast hcross_q
  have hcross_nat : q.num.natAbs * (2 * (n + 2)) = (n + 1) * q.den := by
    have h1 := congrArg Int.natAbs hcross_z
    have e1 : ((2 * (n + 2) : ℤ)) = ((2 * (n + 2) : ℕ) : ℤ) := by norm_cast
    have e2 : (-(n + 1 : ℤ) * (q.den : ℤ)) = -(((n + 1) * q.den : ℕ) : ℤ) := by
      norm_cast
    rw [e1, e2] at h1
    simp only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast] at h1
    exact h1
  have hdvd : q.den ∣ q.num.natAbs * (2 * (n + 2)) := ⟨n + 1, by linarith⟩
  have hdvd2 : q.den ∣ 2 * (n + 2) := q.reduced.symm.dvd_of_dvd_mul_left hdvd
  exact Nat.le_of_dvd (by omega) hdvd2

/-! ## Hyperbolic Case `d ≥ 5` -/

lemma rectHyperbolic_no_rational_fixed {d : ℕ} (hd : 5 ≤ d) (z : RectElem) :
    rectToComplex d z ≠ rectAttractPoint d ∧
    rectToComplex d z ≠ rectRepelPoint d ∧
    rectTailStep d z ≠ z := by
  have hd_real : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsq_d : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (by linarith)
  have hsq_d4 : Real.sqrt ((d : ℝ) - 4) ^ 2 = (d : ℝ) - 4 := Real.sq_sqrt (by linarith)
  have hno_root : ∀ ε : ℝ, ε ^ 2 = 1 →
      rectToComplex d z ≠ (((ε * Real.sqrt ((d : ℝ) - 4) - Real.sqrt (d : ℝ)) / 2 : ℝ) : ℂ) * Complex.I := by
    intro ε hε h
    have him := congrArg Complex.im h
    simp only [rectToComplex, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.ratCast_re, Complex.ratCast_im,
      mul_zero, sub_zero, add_zero, mul_one, zero_mul, zero_add] at him
    have hlin : (2 * (z.t : ℝ) + 1) * Real.sqrt (d : ℝ) = ε * Real.sqrt ((d : ℝ) - 4) := by linarith
    have hsq_eq : ((2 * (z.t : ℝ) + 1) * Real.sqrt (d : ℝ)) ^ 2 =
        (ε * Real.sqrt ((d : ℝ) - 4)) ^ 2 := congrArg (fun x => x ^ 2) hlin
    have hrat_r : ((2 * (z.t : ℝ) + 1) * (d : ℝ)) ^ 2 = (d : ℝ) * ((d : ℝ) - 4) := by
      have h1 : (2 * (z.t : ℝ) + 1) ^ 2 * (d : ℝ) = (d : ℝ) - 4 := by
        calc
          (2 * (z.t : ℝ) + 1) ^ 2 * (d : ℝ)
            = ((2 * (z.t : ℝ) + 1) * Real.sqrt (d : ℝ)) ^ 2 := by
                rw [mul_pow, hsq_d]
          _ = (ε * Real.sqrt ((d : ℝ) - 4)) ^ 2 := hsq_eq
          _ = ε ^ 2 * Real.sqrt ((d : ℝ) - 4) ^ 2 := by rw [mul_pow]
          _ = (d : ℝ) - 4 := by rw [hε, hsq_d4, one_mul]
      calc
        ((2 * (z.t : ℝ) + 1) * (d : ℝ)) ^ 2
          = ((2 * (z.t : ℝ) + 1) ^ 2 * (d : ℝ)) * (d : ℝ) := by ring
        _ = ((d : ℝ) - 4) * (d : ℝ) := by rw [h1]
        _ = (d : ℝ) * ((d : ℝ) - 4) := by ring
    have hrat : ((2 * z.t + 1) * (d : ℚ)) ^ 2 = (d : ℚ) * ((d : ℚ) - 4) := by
      exact_mod_cast hrat_r
    exact not_rat_sq_eq_d_mul_d_sub_four hd _ hrat
  have hno_a : rectToComplex d z ≠ rectAttractPoint d := by
    simpa [rectAttractPoint] using hno_root 1 (by norm_num)
  have hno_r : rectToComplex d z ≠ rectRepelPoint d := by
    simpa [rectRepelPoint, neg_one_mul] using hno_root (-1) (by norm_num)
  refine ⟨hno_a, hno_r, ?_⟩
  intro hfix
  by_cases hz : z = ⟨0, -1⟩
  · subst hz
    unfold rectTailStep rectInv rectNorm at hfix
    have := congrArg RectElem.t hfix
    norm_num at this
  · have hc := congrArg (rectToComplex d) hfix
    rw [rectToComplex_rectTailStep (by omega) hz] at hc
    set τ : ℂ := (Real.sqrt (d : ℝ) : ℂ) * Complex.I
    set ζ : ℂ := rectToComplex d z
    have hden : ζ + τ ≠ 0 := by
      intro h0
      exact hz (rectToComplex_inj (d := d) (by omega) (by
        have hneg : rectToComplex d ⟨0, -1⟩ = -τ := by simp [rectToComplex, τ]
        rw [hneg]; exact eq_neg_of_add_eq_zero_left h0))
    have hquad : ζ * (ζ + τ) = 1 := by
      have := congrArg (fun x => (ζ + τ) * x) hc
      rw [mul_inv_cancel₀ hden] at this
      linear_combination -this
    have hre := congrArg Complex.re hquad
    have him := congrArg Complex.im hquad
    have hsqrt_ne : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
    simp only [ζ, τ, rectToComplex, Complex.mul_re, Complex.add_re, Complex.mul_im,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.ratCast_re, Complex.ratCast_im, Complex.one_re, Complex.one_im,
      mul_zero, sub_zero, add_zero, mul_one, zero_mul, zero_add] at hre him
    have him_r : ((z.s : ℝ) * (2 * (z.t : ℝ) + 1)) * Real.sqrt (d : ℝ) = 0 := by linarith
    have him_q : z.s * (2 * z.t + 1) = 0 := by
      have := (mul_eq_zero.mp him_r).resolve_right hsqrt_ne
      exact_mod_cast this
    have hre_q : z.s ^ 2 - (d : ℚ) * z.t ^ 2 - (d : ℚ) * z.t = 1 := by
      have : (z.s : ℝ) ^ 2 - (d : ℝ) * (z.t : ℝ) ^ 2 - (d : ℝ) * (z.t : ℝ) = 1 := by
        nlinarith [hsq_d]
      exact_mod_cast this
    have hdq : (5 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    rcases mul_eq_zero.mp him_q with hs0 | ht
    · rw [hs0] at hre_q
      have hsq : ((2 * z.t + 1) * (d : ℚ)) ^ 2 = (d : ℚ) * ((d : ℚ) - 4) := by
        linear_combination -4 * (d : ℚ) * hre_q
      exact not_rat_sq_eq_d_mul_d_sub_four hd _ hsq
    · have htval : z.t = -1 / 2 := by linarith
      rw [htval] at hre_q
      have hsq : 0 ≤ z.s ^ 2 := sq_nonneg z.s
      nlinarith

/-- Independent hyperbolic invariant trap strip for `d ≥ 5`: every point with
`0 ≤ z.s < 1` and `-1/2 ≤ z.t < 0` has digit `-√(-d) = (0, -1)` and maps strictly inside
the same strip under `rectStep d`. -/
theorem rect_hyperbolic_strip_invariant (d : ℕ) (hd : 5 ≤ d) (z : RectElem)
    (hs0 : 0 ≤ z.s) (hs1 : z.s < 1) (ht0 : -1 / 2 ≤ z.t) (ht1 : z.t < 0) :
    rectFloor z = (0, -1) ∧
    ∃ z' : RectElem, rectStep d z = some z' ∧
      0 ≤ z'.s ∧ z'.s < 1 ∧ -1 / 2 ≤ z'.t ∧ z'.t < 0 := by
  have hfl : rectFloor z = (0, -1) := by
    unfold rectFloor
    refine Prod.ext ?_ ?_
    · rw [Int.floor_eq_iff]; norm_num; exact ⟨hs0, hs1⟩
    · rw [Int.floor_eq_iff]; norm_num; exact ⟨by linarith, ht1⟩
  have hne : z ≠ ⟨0, -1⟩ := by
    intro h
    have := congrArg RectElem.t h
    linarith
  have hstep : rectStep d z = some (rectTailStep d z) := rectStep_eq_rectTailStep_of_floor hfl hne
  refine ⟨hfl, rectTailStep d z, hstep, ?_, ?_, ?_, ?_⟩
  · unfold rectTailStep rectInv
    exact div_nonneg hs0 (le_of_lt (rectNorm_pos (by omega) (by
      intro h; have := congrArg RectElem.t h; linarith)))
  · unfold rectTailStep rectInv
    have hdq : (5 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    have hy : 1 / 2 ≤ z.t + 1 := by linarith
    have hN_ge : 5 / 4 ≤ rectNorm d ⟨z.s, z.t + 1⟩ := by
      unfold rectNorm
      have hsq : 0 ≤ z.s ^ 2 := sq_nonneg z.s
      nlinarith
    have hN_pos : 0 < rectNorm d ⟨z.s, z.t + 1⟩ := by linarith
    rw [div_lt_one hN_pos]
    linarith
  · unfold rectTailStep rectInv
    have hdq : (5 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    have hy : 1 / 2 ≤ z.t + 1 := by linarith
    have hN_ge : 2 * (z.t + 1) < rectNorm d ⟨z.s, z.t + 1⟩ := by
      unfold rectNorm
      have hsq : 0 ≤ z.s ^ 2 := sq_nonneg z.s
      nlinarith
    have hN_pos : 0 < rectNorm d ⟨z.s, z.t + 1⟩ := by linarith
    rw [le_div_iff₀ hN_pos]
    linarith
  · unfold rectTailStep rectInv
    have hdq : (5 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    have hy : 1 / 2 ≤ z.t + 1 := by linarith
    have hN_pos : 0 < rectNorm d ⟨z.s, z.t + 1⟩ := by
      unfold rectNorm; nlinarith [sq_nonneg z.s]
    rw [div_lt_iff₀ hN_pos]
    linarith

/-- Complete hyperbolic classification for `d ≥ 5`: every `z ∈ ℚ(√(-d))` either terminates in
`ℤ[√(-d)]` or enters a constant-`-√(-d)` tail whose iterates are pairwise distinct (never periodic)
and converge in `ℂ` to the quadratic attracting fixed point `z* = i (√(d - 4) - √d) / 2`
(which does not lie in `ℚ(√(-d))`). -/
theorem rect_hyperbolic_convergence (d : ℕ) (hd : 5 ≤ d) (z : RectElem) :
    (∀ w : RectElem, rectTailStep d w ≠ w) ∧
    (RectTerminates d z ∨
      ∃ N : ℕ,
        (∀ n ≥ N, ∃ w : RectElem, rectOrbit d z n = some w ∧ rectFloor w = (0, -1)) ∧
        (∀ m n : ℕ, N ≤ m → N ≤ n → m ≠ n → rectOrbit d z m ≠ rectOrbit d z n) ∧
        Filter.Tendsto
          (fun n => rectToComplex d ((rectOrbit d z n).getD ⟨0, 0⟩))
          Filter.atTop (nhds (rectAttractPoint d))) := by
  refine ⟨fun w => (rectHyperbolic_no_rational_fixed hd w).2.2, ?_⟩
  rcases rect_eventually_constant_digit d (by omega) z with hterm | ⟨N, htail⟩
  · exact Or.inl hterm
  · right
    rcases htail N le_rfl with ⟨w0, hw0, _⟩
    have hit := rectOrbit_tail_iterate hw0 htail
    -- Set up the Möbius conjugation φ(ζ) = (ζ - z_a) / (ζ - z_r)
    have hd_real : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    set sd : ℝ := Real.sqrt (d : ℝ)
    set sd4 : ℝ := Real.sqrt ((d : ℝ) - 4)
    have hsd_pos : 0 < sd := Real.sqrt_pos.mpr (by linarith)
    have hsd4_pos : 0 < sd4 := Real.sqrt_pos.mpr (by linarith)
    have hsd_sq : sd ^ 2 = (d : ℝ) := Real.sq_sqrt (by linarith)
    have hsd4_sq : sd4 ^ 2 = (d : ℝ) - 4 := Real.sq_sqrt (by linarith)
    have hsd4_lt_sd : sd4 < sd := by
      nlinarith [hsd_pos, hsd4_pos, hsd_sq, hsd4_sq]
    set ra : ℝ := (sd4 - sd) / 2 with hra_def
    set rr : ℝ := (-sd4 - sd) / 2 with hrr_def
    have hra_neg : ra < 0 := by rw [hra_def]; linarith
    have hrr_neg : rr < 0 := by rw [hrr_def]; linarith
    have hra_gt_rr : rr < ra := by rw [hra_def, hrr_def]; linarith
    have hprod_r : ra * rr = 1 := by
      have : ra * rr = (sd ^ 2 - sd4 ^ 2) / 4 := by ring
      rw [this, hsd_sq, hsd4_sq]
      ring
    have hsum_r : ra + rr = -sd := by ring
    set lam : ℝ := ra / rr
    have hlam_pos : 0 < lam := div_pos_of_neg_of_neg hra_neg hrr_neg
    have hlam_lt1 : lam < 1 := by
      unfold lam
      rw [div_lt_one_of_neg hrr_neg]
      exact hra_gt_rr
    set za : ℂ := rectAttractPoint d
    set zr : ℂ := rectRepelPoint d
    have hza_eq : za = (ra : ℂ) * Complex.I := rfl
    have hzr_eq : zr = (rr : ℂ) * Complex.I := rfl
    have hza_zr_sum : za + zr = -((sd : ℂ) * Complex.I) := by
      rw [hza_eq, hzr_eq]
      have : (ra : ℂ) + (rr : ℂ) = -(sd : ℂ) := by exact_mod_cast hsum_r
      linear_combination Complex.I * this
    have hza_zr_prod : za * zr = -1 := by
      rw [hza_eq, hzr_eq]
      have hpr : (ra : ℂ) * (rr : ℂ) = 1 := by exact_mod_cast hprod_r
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      calc
        (ra : ℂ) * Complex.I * ((rr : ℂ) * Complex.I)
          = ((ra : ℂ) * (rr : ℂ)) * Complex.I ^ 2 := by ring
        _ = 1 * (-1) := by rw [hpr, hI2]
        _ = -1 := by ring
    have hza_ne_zr : za ≠ zr := by
      intro h
      have him := congrArg Complex.im h
      simp [hza_eq, hzr_eq] at him
      linarith
    let phi : ℂ → ℂ := fun ζ => (ζ - za) / (ζ - zr)
    have hphi_step : ∀ k : ℕ,
        phi (rectToComplex d ((rectTailStep d)^[k] w0)) =
          ((lam ^ k : ℝ) : ℂ) * phi (rectToComplex d w0) := by
      intro k
      induction k with
      | zero => simp [phi]
      | succ k ih =>
        rw [Function.iterate_succ_apply', rectToComplex_rectTailStep (by omega) (hit k).2.1]
        set ζ : ℂ := rectToComplex d ((rectTailStep d)^[k] w0)
        set τ : ℂ := (sd : ℂ) * Complex.I
        have hζ_add : ζ + τ ≠ 0 := by
          intro h0
          apply (hit k).2.1
          apply rectToComplex_inj (d := d) (by omega)
          have hneg : rectToComplex d ⟨0, -1⟩ = -τ := by simp [rectToComplex, τ, sd]
          rw [hneg]
          exact eq_neg_of_add_eq_zero_left h0
        have hζ_ne_zr : ζ - zr ≠ 0 := sub_ne_zero.mpr (rectHyperbolic_no_rational_fixed hd _).2.1
        have hnext_ne_zr : (ζ + τ)⁻¹ - zr ≠ 0 := by
          have : (ζ + τ)⁻¹ - zr = -zr * (ζ - zr) / (ζ + τ) := by
            field_simp [hζ_add]
            linear_combination -zr * hza_zr_sum + hza_zr_prod
          rw [this]
          refine div_ne_zero (mul_ne_zero (neg_ne_zero.mpr ?_) hζ_ne_zr) hζ_add
          intro h0
          rw [h0, mul_zero] at hza_zr_prod
          norm_num at hza_zr_prod
        have hconj : phi ((ζ + τ)⁻¹) = (lam : ℂ) * phi ζ := by
          unfold phi
          have hnum : (ζ + τ)⁻¹ - za = -za * (ζ - za) / (ζ + τ) := by
            field_simp [hζ_add]
            linear_combination -za * hza_zr_sum + hza_zr_prod
          have hden : (ζ + τ)⁻¹ - zr = -zr * (ζ - zr) / (ζ + τ) := by
            field_simp [hζ_add]
            linear_combination -zr * hza_zr_sum + hza_zr_prod
          rw [hnum, hden]
          have hrr_ne : (rr : ℂ) ≠ 0 := by exact_mod_cast ne_of_lt hrr_neg
          have hzr_ne : zr ≠ 0 := by
            rw [hzr_eq]; exact mul_ne_zero hrr_ne Complex.I_ne_zero
          have hratio : za / zr = (lam : ℂ) := by
            rw [hza_eq, hzr_eq]
            simp only [lam, Complex.ofReal_div]
            field_simp [hrr_ne, Complex.I_ne_zero]
          have hdiv : (-za * (ζ - za) / (ζ + τ)) / (-zr * (ζ - zr) / (ζ + τ)) =
              (za / zr) * ((ζ - za) / (ζ - zr)) := by
            field_simp [hζ_add, hζ_ne_zr, hzr_ne]
          rw [hdiv, hratio]
        rw [hconj, ih]
        push_cast
        ring
    have hphi0_ne : phi (rectToComplex d w0) ≠ 0 := by
      unfold phi
      exact div_ne_zero (sub_ne_zero.mpr (rectHyperbolic_no_rational_fixed hd w0).1)
        (sub_ne_zero.mpr (rectHyperbolic_no_rational_fixed hd w0).2.1)
    refine ⟨N, htail, ?_, ?_⟩
    · intro m n hm hn hmn heq
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hn
      have hj := (hit j).1
      have hl := (hit l).1
      rw [hj, hl] at heq
      have hweq := Option.some.inj heq
      have hpeq := congrArg (fun x => ‖phi (rectToComplex d x)‖) hweq
      rw [hphi_step j, hphi_step l, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg (le_of_lt hlam_pos) j),
          Real.norm_of_nonneg (pow_nonneg (le_of_lt hlam_pos) l)] at hpeq
      have hnorm0 : 0 < ‖phi (rectToComplex d w0)‖ := norm_pos_iff.mpr hphi0_ne
      have hpow_eq : lam ^ j = lam ^ l := mul_right_cancel₀ (ne_of_gt hnorm0) hpeq
      have hjl : j = l := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := pow_lt_pow_right_of_lt_one₀ hlam_pos hlam_lt1 hlt
          linarith
        · have := pow_lt_pow_right_of_lt_one₀ hlam_pos hlam_lt1 hgt
          linarith
      exact hmn (by omega)
    · -- Convergence to za = rectAttractPoint d
      have hpow_zero : Filter.Tendsto (fun k : ℕ => lam ^ k) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hlam_pos) hlam_lt1
      rw [Metric.tendsto_atTop] at hpow_zero ⊢
      intro ε hε
      set c0 : ℝ := ‖phi (rectToComplex d w0)‖
      set cd : ℝ := ‖za - zr‖
      have hc0_pos : 0 < c0 := norm_pos_iff.mpr hphi0_ne
      have hcd_pos : 0 < cd := norm_pos_iff.mpr (sub_ne_zero.mpr hza_ne_zr)
      set δ : ℝ := min (1 / (2 * c0)) (ε / (2 * c0 * cd))
      have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
      rcases hpow_zero δ hδ_pos with ⟨K, hK⟩
      refine ⟨N + K, fun n hn => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = N + k := ⟨n - N, by omega⟩
      have hk_ge : K ≤ k := by omega
      have hlam_k : lam ^ k < δ := by
        have := hK k hk_ge
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (le_of_lt hlam_pos) k)] at this
        exact this
      have hget : (rectOrbit d z (N + k)).getD ⟨0, 0⟩ = (rectTailStep d)^[k] w0 := by
        rw [(hit k).1]; rfl
      rw [hget, dist_eq_norm]
      set ζ : ℂ := rectToComplex d ((rectTailStep d)^[k] w0)
      set wk : ℂ := phi ζ
      have hwk_norm : ‖wk‖ = lam ^ k * c0 := by
        simp only [wk, ζ, hphi_step k, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg (le_of_lt hlam_pos) k), c0]
      have hwk_lt_half : ‖wk‖ < 1 / 2 := by
        have h1 : lam ^ k < 1 / (2 * c0) := lt_of_lt_of_le hlam_k (min_le_left _ _)
        rw [hwk_norm]
        have := mul_lt_mul_of_pos_right h1 hc0_pos
        field_simp [ne_of_gt hc0_pos] at this
        linarith
      have h1mw_ge : (1 : ℝ) / 2 ≤ ‖(1 : ℂ) - wk‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) wk
        simp only [norm_one] at htri
        linarith
      have h1mw_ne : (1 : ℂ) - wk ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at h1mw_ge
        linarith
      have hζ_ne_zr : ζ - zr ≠ 0 := sub_ne_zero.mpr (rectHyperbolic_no_rational_fixed hd _).2.1
      have hident : ζ - za = (wk / (1 - wk)) * (za - zr) := by
        have hwk_def : wk * (ζ - zr) = ζ - za := div_mul_cancel₀ (ζ - za) hζ_ne_zr
        have h1 : (1 - wk) * (ζ - za) = wk * (za - zr) := by linear_combination -hwk_def
        field_simp [h1mw_ne]
        linear_combination h1
      rw [hident, norm_mul, norm_div]
      have hdiv_le : ‖wk‖ / ‖(1 : ℂ) - wk‖ ≤ 2 * ‖wk‖ := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [norm_nonneg wk]
      have hbound : ‖wk‖ / ‖(1 : ℂ) - wk‖ * cd ≤ 2 * ‖wk‖ * cd :=
        mul_le_mul_of_nonneg_right hdiv_le (le_of_lt hcd_pos)
      have hlt_eps : 2 * ‖wk‖ * cd < ε := by
        have h2 : lam ^ k < ε / (2 * c0 * cd) := lt_of_lt_of_le hlam_k (min_le_right _ _)
        rw [hwk_norm]
        have hpos2 : 0 < 2 * c0 * cd := by positivity
        have := (lt_div_iff₀ hpos2).mp h2
        linarith
      exact lt_of_le_of_lt hbound hlt_eps

end FloorCFQuadraticOrders
