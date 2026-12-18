/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FloorCFQuadraticOrders.Defs

import Mathlib.Tactic

/-!
# Complex Embedding Homomorphism Laws

Generated and checked by AI systems.

Proves that the exact rational coordinate maps `rectStep` and `obliqueStep`
match complex inversion `z ↦ (z - floor(z))⁻¹` under the canonical embeddings
`rectToComplex` and `obliqueToComplex`.
-/

@[expose] public section

namespace FloorCFQuadraticOrders

@[ext]
lemma RectElem.ext {a b : RectElem} (hs : a.s = b.s) (ht : a.t = b.t) : a = b := by
  cases a; cases b; simp_all

@[ext]
lemma ObliqueElem.ext {a b : ObliqueElem} (hs : a.s = b.s) (ht : a.t = b.t) : a = b := by
  cases a; cases b; simp_all

lemma rectNorm_pos {d : ℕ} (hd : 1 ≤ d) {z : RectElem} (hz : z ≠ ⟨0, 0⟩) :
    0 < rectNorm d z := by
  unfold rectNorm
  have hdq : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  by_cases hs : z.s = 0
  · have ht : z.t ≠ 0 := by
      intro h0
      exact hz (by cases z; simp_all)
    have htsq : 0 < z.t ^ 2 := sq_pos_of_ne_zero ht
    nlinarith
  · have hssq : 0 < z.s ^ 2 := sq_pos_of_ne_zero hs
    have htsq : 0 ≤ z.t ^ 2 := sq_nonneg z.t
    nlinarith

lemma rectNorm_nonneg (d : ℕ) (z : RectElem) : 0 ≤ rectNorm d z := by
  unfold rectNorm
  have hdq : (0 : ℚ) ≤ (d : ℚ) := Nat.cast_nonneg d
  have h1 : 0 ≤ z.s ^ 2 := sq_nonneg z.s
  have h2 : 0 ≤ z.t ^ 2 := sq_nonneg z.t
  nlinarith

lemma rectNorm_eq_zero_iff {d : ℕ} (hd : 1 ≤ d) (z : RectElem) :
    rectNorm d z = 0 ↔ z = ⟨0, 0⟩ := by
  constructor
  · intro h
    by_contra hne
    exact ne_of_gt (rectNorm_pos hd hne) h
  · rintro rfl
    simp [rectNorm]

lemma rectNorm_rectInv {d : ℕ} (hd : 1 ≤ d) {z : RectElem} (hz : z ≠ ⟨0, 0⟩) :
    rectNorm d (rectInv d z) = (rectNorm d z)⁻¹ := by
  have hN : rectNorm d z ≠ 0 := ne_of_gt (rectNorm_pos hd hz)
  have hN' : z.s ^ 2 + (d : ℚ) * z.t ^ 2 ≠ 0 := hN
  simp only [rectNorm, rectInv]
  field_simp [hN']

lemma rectInv_inv {d : ℕ} (hd : 1 ≤ d) {z : RectElem} (hz : z ≠ ⟨0, 0⟩) :
    rectInv d (rectInv d z) = z := by
  have hN : rectNorm d z ≠ 0 := ne_of_gt (rectNorm_pos hd hz)
  have hNinv : rectNorm d (rectInv d z) = (rectNorm d z)⁻¹ := rectNorm_rectInv hd hz
  refine RectElem.ext ?_ ?_
  · change (rectInv d z).s / rectNorm d (rectInv d z) = z.s
    rw [hNinv]
    simp only [rectInv]
    field_simp [hN]
  · change -(rectInv d z).t / rectNorm d (rectInv d z) = z.t
    rw [hNinv]
    simp only [rectInv]
    field_simp [hN]

lemma rectToComplex_ne_zero {d : ℕ} (hd : 1 ≤ d) {z : RectElem} (hz : z ≠ ⟨0, 0⟩) :
    rectToComplex d z ≠ 0 := by
  intro h
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hd)
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [rectToComplex, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.ratCast_re, Complex.ratCast_im,
    Complex.zero_re, Complex.add_im, Complex.mul_im, Complex.zero_im,
    mul_zero, sub_zero, add_zero, mul_one, zero_mul, zero_add] at hre him
  have hs : z.s = 0 := by exact_mod_cast hre
  have hsqrt : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
  have ht_real : (z.t : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right hsqrt
  have ht : z.t = 0 := by exact_mod_cast ht_real
  exact hz (by cases z; simp_all)

lemma rectToComplex_rectInv {d : ℕ} (hd : 1 ≤ d) {z : RectElem} (hz : z ≠ ⟨0, 0⟩) :
    rectToComplex d (rectInv d z) = (rectToComplex d z)⁻¹ := by
  have hcz : rectToComplex d z ≠ 0 := rectToComplex_ne_zero hd hz
  have hNpos : 0 < rectNorm d z := rectNorm_pos hd hz
  have hNne : (rectNorm d z : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hNpos)
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hsq : ((Real.sqrt (d : ℝ) : ℂ) ^ 2) = (d : ℂ) := by
    norm_cast
    exact Real.sq_sqrt hd_nonneg
  apply eq_inv_of_mul_eq_one_left
  simp only [rectToComplex, rectInv, Rat.cast_div, Rat.cast_neg]
  have hnorm_c : (rectNorm d z : ℂ) = (z.s : ℂ) ^ 2 + (d : ℂ) * (z.t : ℂ) ^ 2 := by
    simp only [rectNorm]
    push_cast
    ring
  field_simp [hNne]
  rw [hnorm_c]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination -(z.t : ℂ) ^ 2 * Complex.I ^ 2 * hsq - (z.t : ℂ) ^ 2 * (d : ℂ) * hI2

/-- Under the canonical embedding `rectToComplex`, every non-terminating step of `rectStep d`
equals `1 / (z - floor(z))` in `ℂ`. -/
theorem rectToComplex_rectStep {d : ℕ} (hd : 1 ≤ d) {z z' : RectElem}
    (hstep : rectStep d z = some z') :
    rectToComplex d z' =
      (rectToComplex d z -
        (((rectFloor z).1 : ℂ) +
          ((rectFloor z).2 : ℂ) * ((Real.sqrt (d : ℝ) : ℂ) * Complex.I)))⁻¹ := by
  by_cases hw : rectFrac z = ⟨0, 0⟩
  · simp [rectStep, hw] at hstep
  · simp only [rectStep, hw, ↓reduceIte, Option.some.injEq] at hstep
    subst hstep
    rw [rectToComplex_rectInv hd hw]
    congr 1
    simp only [rectToComplex, rectFrac, rectFloor, Rat.cast_sub, Rat.cast_intCast]
    ring

lemma obliqueNorm_pos {c : ℕ} (hc : 1 ≤ c) {z : ObliqueElem} (hz : z ≠ ⟨0, 0⟩) :
    0 < obliqueNorm c z := by
  unfold obliqueNorm
  have hcq : (1 : ℚ) ≤ (c : ℚ) := by exact_mod_cast hc
  have hdecomp :
      z.s ^ 2 - z.s * z.t + (c : ℚ) * z.t ^ 2 =
        (z.s - z.t / 2) ^ 2 + ((c : ℚ) - 1 / 4) * z.t ^ 2 := by ring
  rw [hdecomp]
  by_cases ht : z.t = 0
  · have hs : z.s ≠ 0 := by
      intro h0
      exact hz (by cases z; simp_all)
    rw [ht]
    have hssq : 0 < z.s ^ 2 := sq_pos_of_ne_zero hs
    nlinarith
  · have htsq : 0 < z.t ^ 2 := sq_pos_of_ne_zero ht
    have hsq : 0 ≤ (z.s - z.t / 2) ^ 2 := sq_nonneg _
    nlinarith

lemma obliqueToComplex_ne_zero {c : ℕ} (hc : 1 ≤ c) {z : ObliqueElem} (hz : z ≠ ⟨0, 0⟩) :
    obliqueToComplex c z ≠ 0 := by
  intro h
  have hc_real : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hdisc_pos : (0 : ℝ) < 4 * (c : ℝ) - 1 := by linarith
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [obliqueToComplex, Complex.add_re, Complex.mul_re, Complex.div_ofNat_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.ratCast_re, Complex.ratCast_im, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
    Complex.add_im, Complex.mul_im, Complex.div_ofNat_im,
    mul_zero, sub_zero, add_zero, mul_one, zero_mul, zero_add] at hre him
  have hsqrt : Real.sqrt (4 * (c : ℝ) - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdisc_pos)
  have ht_real : (z.t : ℝ) = 0 := by
    have : (z.t : ℝ) * (Real.sqrt (4 * (c : ℝ) - 1) / 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with ht0 | hdiv0
    · exact ht0
    · exfalso
      have : Real.sqrt (4 * (c : ℝ) - 1) = 0 := by linarith
      exact hsqrt this
  have hs_real : (z.s : ℝ) = 0 := by linarith
  have hs : z.s = 0 := by exact_mod_cast hs_real
  have ht : z.t = 0 := by exact_mod_cast ht_real
  exact hz (by cases z; simp_all)

lemma obliqueToComplex_obliqueInv {c : ℕ} (hc : 1 ≤ c) {z : ObliqueElem} (hz : z ≠ ⟨0, 0⟩) :
    obliqueToComplex c (obliqueInv c z) = (obliqueToComplex c z)⁻¹ := by
  have hNpos : 0 < obliqueNorm c z := obliqueNorm_pos hc hz
  have hNne : (obliqueNorm c z : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hNpos)
  have hc_real : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hdisc_nonneg : (0 : ℝ) ≤ 4 * (c : ℝ) - 1 := by linarith
  have hsq : ((Real.sqrt (4 * (c : ℝ) - 1) : ℂ) ^ 2) = (4 * (c : ℂ) - 1) := by
    have hr : Real.sqrt (4 * (c : ℝ) - 1) ^ 2 = 4 * (c : ℝ) - 1 := Real.sq_sqrt hdisc_nonneg
    exact_mod_cast hr
  apply eq_inv_of_mul_eq_one_left
  simp only [obliqueToComplex, obliqueInv, Rat.cast_div, Rat.cast_sub, Rat.cast_neg]
  have hnorm_c :
      (obliqueNorm c z : ℂ) = (z.s : ℂ) ^ 2 - (z.s : ℂ) * (z.t : ℂ) + (c : ℂ) * (z.t : ℂ) ^ 2 := by
    simp only [obliqueNorm]
    push_cast
    ring
  field_simp [hNne]
  rw [hnorm_c]
  set r : ℂ := (Real.sqrt (4 * (c : ℝ) - 1) : ℂ)
  have hr2 : r ^ 2 = 4 * (c : ℂ) - 1 := hsq
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination
    -(z.t : ℂ) ^ 2 * Complex.I ^ 2 * hr2 - (z.t : ℂ) ^ 2 * (4 * (c : ℂ) - 1) * hI2

/-- Under the canonical embedding `obliqueToComplex`, every non-terminating step of
`obliqueStep c` equals `1 / (z - floor(z))` in `ℂ`. -/
theorem obliqueToComplex_obliqueStep {c : ℕ} (hc : 1 ≤ c) {z z' : ObliqueElem}
    (hstep : obliqueStep c z = some z') :
    obliqueToComplex c z' =
      (obliqueToComplex c z -
        (((obliqueFloor z).1 : ℂ) +
          ((obliqueFloor z).2 : ℂ) *
            (((-1 : ℂ) + (Real.sqrt (4 * (c : ℝ) - 1) : ℂ) * Complex.I) / 2)))⁻¹ := by
  by_cases hw : obliqueFrac z = ⟨0, 0⟩
  · simp [obliqueStep, hw] at hstep
  · simp only [obliqueStep, hw, ↓reduceIte, Option.some.injEq] at hstep
    subst hstep
    rw [obliqueToComplex_obliqueInv hc hw]
    congr 1
    simp only [obliqueToComplex, obliqueFrac, obliqueFloor, Rat.cast_sub, Rat.cast_intCast]
    ring

end FloorCFQuadraticOrders
