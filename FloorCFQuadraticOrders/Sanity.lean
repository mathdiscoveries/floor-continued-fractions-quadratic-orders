/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FloorCFQuadraticOrders.Defs
public import FloorCFQuadraticOrders.ComplexEmbedding
public import FloorCFQuadraticOrders.RectDescent
public import FloorCFQuadraticOrders.EllipticParabolicHyperbolic
public import FloorCFQuadraticOrders.ObliqueDescent

import Mathlib.Tactic

/-!
# Sanity Checks and Hypothesis-Satisfiability Witnesses (`Sanity.lean`)

Generated and checked by AI systems.

Provides:
1. Positive and negative calibration tests for every definition in `FloorCFQuadraticOrders.Defs`,
2. Canonical `*_nonvacuous` hypothesis-satisfiability witnesses for every binder-bearing compared
   theorem in `Challenge.lean`.
-/

@[expose] public section

namespace FloorCFQuadraticOrders

/-! ## Positive and Negative Definition Calibrations -/

theorem sanity_rectFloor_pos : rectFloor ⟨3 / 4, -1 / 2⟩ = (0, -1) := by
  unfold rectFloor
  refine Prod.ext ?_ ?_ <;> (rw [Int.floor_eq_iff]; norm_num)

theorem sanity_rectFloor_neg : rectFloor ⟨3 / 4, -1 / 2⟩ ≠ (0, 0) := by
  rw [sanity_rectFloor_pos]; decide

theorem sanity_rectFrac_pos : rectFrac ⟨3 / 4, -1 / 2⟩ = ⟨3 / 4, 1 / 2⟩ := by
  have hfl := sanity_rectFloor_pos
  have h1 : ⌊(3 / 4 : ℚ)⌋ = 0 := congrArg Prod.fst hfl
  have h2 : ⌊(-1 / 2 : ℚ)⌋ = -1 := congrArg Prod.snd hfl
  unfold rectFrac; rw [h1, h2]; apply RectElem.ext <;> norm_num

theorem sanity_rectFrac_neg : rectFrac ⟨3 / 4, -1 / 2⟩ ≠ ⟨0, 0⟩ := by
  rw [sanity_rectFrac_pos]
  intro h; have := congrArg RectElem.s h; norm_num at this

theorem sanity_rectNorm_pos : rectNorm 1 ⟨3 / 4, 1 / 2⟩ = 13 / 16 := by
  unfold rectNorm; norm_num

theorem sanity_rectNorm_neg : rectNorm 1 ⟨3 / 4, 1 / 2⟩ ≠ 1 := by
  unfold rectNorm; norm_num

theorem sanity_rectInv_pos : rectInv 1 ⟨3 / 4, 1 / 2⟩ = ⟨12 / 13, -8 / 13⟩ := by
  unfold rectInv rectNorm; apply RectElem.ext <;> norm_num

theorem sanity_rectInv_neg : rectInv 1 ⟨3 / 4, 1 / 2⟩ ≠ ⟨3 / 4, -1 / 2⟩ := by
  rw [sanity_rectInv_pos]
  intro h; have := congrArg RectElem.s h; norm_num at this

theorem sanity_rectStep_pos : rectStep 1 ⟨3 / 4, -1 / 2⟩ = some ⟨12 / 13, -8 / 13⟩ := by
  unfold rectStep
  rw [sanity_rectFrac_pos]
  have hne : (⟨3 / 4, 1 / 2⟩ : RectElem) ≠ ⟨0, 0⟩ := by
    intro h; have := congrArg RectElem.s h; norm_num at this
  simp only [hne, ↓reduceIte]
  rw [sanity_rectInv_pos]

theorem sanity_rectStep_neg : rectStep 1 ⟨2, -3⟩ = none := by
  unfold rectStep rectFrac
  have h1 : ⌊(2 : ℚ)⌋ = 2 := by rw [Int.floor_eq_iff]; norm_num
  have h2 : ⌊(-3 : ℚ)⌋ = -3 := by rw [Int.floor_eq_iff]; norm_num
  simp [h1, h2]

theorem sanity_rectOrbit_pos : rectOrbit 1 ⟨3 / 4, -1 / 2⟩ 1 = some ⟨12 / 13, -8 / 13⟩ := by
  simp [rectOrbit, sanity_rectStep_pos]

theorem sanity_rectOrbit_neg : rectOrbit 1 ⟨2, -3⟩ 1 = none := by
  simp [rectOrbit, sanity_rectStep_neg]

theorem sanity_RectTerminates_pos : RectTerminates 1 ⟨2, -3⟩ :=
  ⟨1, sanity_rectOrbit_neg⟩

theorem sanity_RectTerminates_neg : ¬ RectTerminates 1 ⟨3 / 4, -1 / 2⟩ := by
  have h3 := rect_elliptic_infinitely_many_disjoint_cycles.1.2.2.1
  have hper : ∀ k, rectOrbit 1 ⟨3 / 4, -1 / 2⟩ (3 * k) = some ⟨3 / 4, -1 / 2⟩ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ, rectOrbit_add 1 ⟨3 / 4, -1 / 2⟩ (3 * k) 3, ih]
      exact h3
  rintro ⟨n, hn⟩
  have hnone := rectOrbit_none_add 1 ⟨3 / 4, -1 / 2⟩ hn (2 * n + 3)
  have hsome := hper (n + 1)
  have heq : 3 * (n + 1) = n + (2 * n + 3) := by omega
  rw [heq, hnone] at hsome
  cases hsome

theorem sanity_RectInfinite_pos : RectInfinite 1 ⟨3 / 4, -1 / 2⟩ := by
  rw [← not_not (a := RectInfinite 1 ⟨3 / 4, -1 / 2⟩), ← rectTerminates_iff_not_infinite]
  exact sanity_RectTerminates_neg

theorem sanity_RectInfinite_neg : ¬ RectInfinite 1 ⟨2, -3⟩ := by
  rw [← rectTerminates_iff_not_infinite]
  exact sanity_RectTerminates_pos

theorem sanity_rectTailStep_pos : rectTailStep 3 ⟨1 / 2, -1 / 2⟩ = ⟨1 / 2, -1 / 2⟩ := by
  unfold rectTailStep rectInv rectNorm; apply RectElem.ext <;> norm_num

theorem sanity_rectTailStep_neg : rectTailStep 1 ⟨3 / 4, -1 / 2⟩ ≠ ⟨3 / 4, -1 / 2⟩ := by
  unfold rectTailStep rectInv rectNorm
  intro h; have := congrArg RectElem.s h; norm_num at this

theorem sanity_rectToComplex_pos : rectToComplex 1 ⟨3, 4⟩ = 3 + 4 * Complex.I := by
  unfold rectToComplex; norm_num

theorem sanity_rectToComplex_neg : rectToComplex 1 ⟨3, 4⟩ ≠ 0 :=
  rectToComplex_ne_zero le_rfl (by intro h; have := congrArg RectElem.s h; norm_num at this)

theorem sanity_rectAttractPoint_pos : (rectAttractPoint 5).re = 0 := by
  unfold rectAttractPoint; simp

theorem sanity_rectAttractPoint_neg : rectAttractPoint 5 ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [rectAttractPoint, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.zero_im, mul_one, mul_zero, add_zero] at him
  have hsq5 : Real.sqrt (5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5pos : 0 < Real.sqrt (5 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have h1 : Real.sqrt ((5 : ℝ) - 4) = 1 := by norm_num
  rw [show ((5 : ℕ) : ℝ) = 5 by norm_num, h1] at him
  nlinarith

theorem sanity_rectRepelPoint_pos : (rectRepelPoint 5).re = 0 := by
  unfold rectRepelPoint; simp

theorem sanity_rectRepelPoint_neg : rectRepelPoint 5 ≠ rectAttractPoint 5 := by
  intro h
  have him := congrArg Complex.im h
  simp only [rectRepelPoint, rectAttractPoint, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero] at him
  have h1 : Real.sqrt ((5 : ℝ) - 4) = 1 := by norm_num
  rw [show ((5 : ℕ) : ℝ) = 5 by norm_num, h1] at him
  linarith

theorem sanity_parabolicPoint_pos : parabolicPoint ⟨0, -1⟩ = ⟨0, -1 / 4⟩ := by
  unfold parabolicPoint rectNorm; apply RectElem.ext <;> norm_num

theorem sanity_parabolicPoint_neg : parabolicPoint ⟨0, -1⟩ ≠ ⟨0, -1 / 2⟩ := by
  rw [sanity_parabolicPoint_pos]
  intro h; have := congrArg RectElem.t h; norm_num at this

theorem sanity_obliqueFloor_pos : obliqueFloor ⟨-1 / 10, -3 / 5⟩ = (-1, -1) := by
  unfold obliqueFloor
  refine Prod.ext ?_ ?_ <;> (rw [Int.floor_eq_iff]; norm_num)

theorem sanity_obliqueFloor_neg : obliqueFloor ⟨-1 / 10, -3 / 5⟩ ≠ (0, -1) := by
  rw [sanity_obliqueFloor_pos]; decide

theorem sanity_obliqueFrac_pos : obliqueFrac ⟨-1 / 10, -3 / 5⟩ = ⟨9 / 10, 2 / 5⟩ := by
  have hfl := sanity_obliqueFloor_pos
  have h1 : ⌊(-1 / 10 : ℚ)⌋ = -1 := congrArg Prod.fst hfl
  have h2 : ⌊(-3 / 5 : ℚ)⌋ = -1 := congrArg Prod.snd hfl
  unfold obliqueFrac; rw [h1, h2]; apply ObliqueElem.ext <;> norm_num

theorem sanity_obliqueFrac_neg : obliqueFrac ⟨-1 / 10, -3 / 5⟩ ≠ ⟨0, 0⟩ := by
  rw [sanity_obliqueFrac_pos]
  intro h; have := congrArg ObliqueElem.s h; norm_num at this

theorem sanity_obliqueNorm_pos : obliqueNorm 2 ⟨1, 1⟩ = 2 := by
  unfold obliqueNorm; norm_num

theorem sanity_obliqueNorm_neg : obliqueNorm 2 ⟨1, 1⟩ ≠ 1 := by
  unfold obliqueNorm; norm_num

theorem sanity_obliqueInv_pos : obliqueInv 3 ⟨9 / 10, 2 / 5⟩ = ⟨50 / 93, -40 / 93⟩ := by
  unfold obliqueInv obliqueNorm; apply ObliqueElem.ext <;> norm_num

theorem sanity_obliqueInv_neg : obliqueInv 3 ⟨9 / 10, 2 / 5⟩ ≠ ⟨0, 0⟩ := by
  rw [sanity_obliqueInv_pos]
  intro h; have := congrArg ObliqueElem.s h; norm_num at this

theorem sanity_obliqueStep_pos : obliqueStep 3 ⟨-1 / 10, -3 / 5⟩ = some ⟨50 / 93, -40 / 93⟩ := by
  unfold obliqueStep
  rw [sanity_obliqueFrac_pos]
  have hne : (⟨9 / 10, 2 / 5⟩ : ObliqueElem) ≠ ⟨0, 0⟩ := by
    intro h; have := congrArg ObliqueElem.s h; norm_num at this
  simp [hne, sanity_obliqueInv_pos]

theorem sanity_obliqueStep_neg : obliqueStep 2 ⟨1, -2⟩ = none := by
  unfold obliqueStep obliqueFrac
  have h1 : ⌊(1 : ℚ)⌋ = 1 := by rw [Int.floor_eq_iff]; norm_num
  have h2 : ⌊(-2 : ℚ)⌋ = -2 := by rw [Int.floor_eq_iff]; norm_num
  simp [h1, h2]

theorem sanity_obliqueOrbit_pos : obliqueOrbit 3 ⟨-1 / 10, -3 / 5⟩ 1 = some ⟨50 / 93, -40 / 93⟩ := by
  simp [obliqueOrbit, sanity_obliqueStep_pos]

theorem sanity_obliqueOrbit_neg : obliqueOrbit 2 ⟨1, -2⟩ 1 = none := by
  simp [obliqueOrbit, sanity_obliqueStep_neg]

theorem sanity_ObliqueTerminates_pos : ObliqueTerminates 2 ⟨1, -2⟩ :=
  ⟨1, sanity_obliqueOrbit_neg⟩

theorem sanity_ObliqueTerminates_neg : ¬ ObliqueTerminates 3 ⟨-1 / 10, -3 / 5⟩ :=
  oblique_d11_six_cycle.2.2.2.2.2.2.2

theorem sanity_ObliqueInfinite_pos : ObliqueInfinite 3 ⟨-1 / 10, -3 / 5⟩ := by
  rw [← not_not (a := ObliqueInfinite 3 ⟨-1 / 10, -3 / 5⟩), ← obliqueTerminates_iff_not_infinite]
  exact sanity_ObliqueTerminates_neg

theorem sanity_ObliqueInfinite_neg : ¬ ObliqueInfinite 2 ⟨1, -2⟩ := by
  rw [← obliqueTerminates_iff_not_infinite]
  exact sanity_ObliqueTerminates_pos

theorem sanity_obliqueToComplex_pos : obliqueToComplex 2 ⟨1, 0⟩ = 1 := by
  unfold obliqueToComplex; simp

theorem sanity_obliqueToComplex_neg : obliqueToComplex 2 ⟨1, 0⟩ ≠ 0 := by
  rw [sanity_obliqueToComplex_pos]; norm_num

/-! ## Canonical Hypothesis-Satisfiability Witnesses for Binder-Bearing Compared Theorems -/

theorem rectToComplex_rectStep_nonvacuous :
    ∃ (d : ℕ) (_ : 1 ≤ d) (z z' : RectElem) (_ : rectStep d z = some z'), True :=
  ⟨1, le_rfl, ⟨3 / 4, -1 / 2⟩, ⟨12 / 13, -8 / 13⟩, sanity_rectStep_pos, trivial⟩

theorem obliqueToComplex_obliqueStep_nonvacuous :
    ∃ (c : ℕ) (_ : 1 ≤ c) (z z' : ObliqueElem) (_ : obliqueStep c z = some z'), True :=
  ⟨3, by omega, ⟨-1 / 10, -3 / 5⟩, ⟨50 / 93, -40 / 93⟩, sanity_obliqueStep_pos, trivial⟩

theorem rectTerminates_of_real_nonvacuous :
    ∃ (d : ℕ) (s : ℚ), True :=
  ⟨1, 3 / 2, trivial⟩

theorem rect_eventually_constant_digit_nonvacuous :
    ∃ (d : ℕ) (_ : 1 ≤ d) (z₀ : RectElem), True :=
  ⟨1, le_rfl, ⟨3 / 4, -1 / 2⟩, trivial⟩

theorem rect_elliptic_mobius_period_nonvacuous :
    ∃ (z : RectElem), True :=
  ⟨⟨3 / 4, -1 / 2⟩, trivial⟩

theorem rect_elliptic_classification_nonvacuous :
    ∃ (z : RectElem), True :=
  ⟨⟨3 / 4, -1 / 2⟩, trivial⟩

theorem rect_parabolic_half_strip_invariant_nonvacuous :
    ∃ (u : RectElem) (_ : 0 ≤ u.s) (_ : u.t < -1 / 2), True :=
  ⟨⟨0, -1⟩, by norm_num, by norm_num, trivial⟩

theorem rect_parabolic_d4_dichotomy_nonvacuous :
    ∃ (z : RectElem), True :=
  ⟨⟨0, -1 / 4⟩, trivial⟩

theorem rect_parabolic_linear_denom_witness_nonvacuous :
    ∃ (n : ℕ), True :=
  ⟨0, trivial⟩

theorem rect_hyperbolic_strip_invariant_nonvacuous :
    ∃ (d : ℕ) (_ : 5 ≤ d) (z : RectElem)
      (_ : 0 ≤ z.s) (_ : z.s < 1) (_ : -1 / 2 ≤ z.t) (_ : z.t < 0), True :=
  ⟨5, le_rfl, ⟨0, -1 / 4⟩, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem rect_hyperbolic_convergence_nonvacuous :
    ∃ (d : ℕ) (_ : 5 ≤ d) (z : RectElem), True :=
  ⟨5, le_rfl, ⟨0, -1 / 4⟩, trivial⟩

theorem oblique_d7_universal_termination_nonvacuous :
    ∃ (z₀ : ObliqueElem), True :=
  ⟨⟨1 / 2, -1 / 2⟩, trivial⟩

theorem oblique_d3_universal_termination_nonvacuous :
    ∃ (z₀ : ObliqueElem), True :=
  ⟨⟨1 / 2, -1 / 2⟩, trivial⟩

section DefinitionTests

theorem sanity_rectStep_ne_none : rectStep 1 ⟨3 / 4, -1 / 2⟩ ≠ none := by
  rw [sanity_rectStep_pos]; exact Option.some_ne_none _

theorem sanity_rectOrbit_ne_none : rectOrbit 1 ⟨3 / 4, -1 / 2⟩ 1 ≠ none := by
  rw [sanity_rectOrbit_pos]; exact Option.some_ne_none _

theorem sanity_obliqueStep_ne_none : obliqueStep 3 ⟨-1 / 10, -3 / 5⟩ ≠ none := by
  rw [sanity_obliqueStep_pos]; exact Option.some_ne_none _

theorem sanity_obliqueOrbit_ne_none : obliqueOrbit 3 ⟨-1 / 10, -3 / 5⟩ 1 ≠ none := by
  rw [sanity_obliqueOrbit_pos]; exact Option.some_ne_none _

theorem sanity_instDecidableEqRectElem_decEq_pos :
    @decide _ (instDecidableEqRectElem.decEq (⟨1, 0⟩ : RectElem) ⟨1, 0⟩) = true :=
  @decide_eq_true _ (instDecidableEqRectElem.decEq (⟨1, 0⟩ : RectElem) ⟨1, 0⟩) rfl

theorem sanity_instDecidableEqRectElem_decEq_neg :
    @decide _ (instDecidableEqRectElem.decEq (⟨1, 0⟩ : RectElem) ⟨0, 1⟩) ≠ true := by
  intro h
  have h' := @of_decide_eq_true _
    (instDecidableEqRectElem.decEq (⟨1, 0⟩ : RectElem) ⟨0, 1⟩) h
  have := congrArg RectElem.s h'
  norm_num at this

theorem sanity_instDecidableEqObliqueElem_decEq_pos :
    @decide _ (instDecidableEqObliqueElem.decEq (⟨1, 0⟩ : ObliqueElem) ⟨1, 0⟩) = true :=
  @decide_eq_true _ (instDecidableEqObliqueElem.decEq (⟨1, 0⟩ : ObliqueElem) ⟨1, 0⟩) rfl

theorem sanity_instDecidableEqObliqueElem_decEq_neg :
    @decide _ (instDecidableEqObliqueElem.decEq (⟨1, 0⟩ : ObliqueElem) ⟨0, 1⟩) ≠ true := by
  intro h
  have h' := @of_decide_eq_true _
    (instDecidableEqObliqueElem.decEq (⟨1, 0⟩ : ObliqueElem) ⟨0, 1⟩) h
  have := congrArg ObliqueElem.s h'
  norm_num at this

end DefinitionTests

end FloorCFQuadraticOrders
