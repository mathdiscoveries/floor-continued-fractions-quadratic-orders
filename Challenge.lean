/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Rat.Floor

import Mathlib.Tactic

/-!
# Palomar Challenge Specification (`Challenge.lean`)

Generated and checked by AI systems.

Standalone public theorem specification for the Floor Continued Fractions over Imaginary
Quadratic Orders formalization (`15` compared theorems covering rectangular orders `ℤ[√(-d)]`
for all `d ≥ 1` and oblique half-integral orders `ℤ[(-1 + √(-(4c - 1)))/2]` for `c = 1, 2, 3`).
All definitions match `FloorCFQuadraticOrders/Defs.lean` verbatim so Palomar Comparator verifies
byte-identical types.
-/

@[expose] public section

namespace FloorCFQuadraticOrders

/-! ## Rectangular Basis `(1, √(-d))` -/

/-- An element `s + t √(-d)` of the imaginary quadratic field `ℚ(√(-d))`
expressed in the rectangular `ℤ`-basis `(1, √(-d))`. -/
structure RectElem where
  /-- Rational coefficient of `1`. -/
  s : ℚ
  /-- Rational coefficient of `√(-d)`. -/
  t : ℚ
  deriving DecidableEq, Repr

/-- Coordinate floor `(⌊s⌋, ⌊t⌋) ∈ ℤ × ℤ` of `z = s + t √(-d)`. -/
def rectFloor (z : RectElem) : ℤ × ℤ :=
  (⌊z.s⌋, ⌊z.t⌋)

/-- Coordinate fractional part `z - floor(z) = (s - ⌊s⌋) + (t - ⌊t⌋) √(-d)`. -/
def rectFrac (z : RectElem) : RectElem :=
  ⟨z.s - (⌊z.s⌋ : ℚ), z.t - (⌊z.t⌋ : ℚ)⟩

/-- Field norm `N(s + t √(-d)) = s² + d t²` in `ℚ(√(-d))`. -/
def rectNorm (d : ℕ) (z : RectElem) : ℚ :=
  z.s ^ 2 + (d : ℚ) * z.t ^ 2

/-- Field reciprocal `(s + t √(-d))⁻¹ = (s - t √(-d)) / (s² + d t²)`. -/
def rectInv (d : ℕ) (z : RectElem) : RectElem :=
  ⟨z.s / rectNorm d z, -z.t / rectNorm d z⟩

/-- One step of the rectangular floor continued fraction `z ↦ 1 / (z - floor(z))`.
Returns `none` iff `z ∈ ℤ[√(-d)]` (zero fractional remainder), terminating the expansion. -/
def rectStep (d : ℕ) (z : RectElem) : Option RectElem :=
  let w := rectFrac z
  if w = ⟨0, 0⟩ then none else some (rectInv d w)

/-- The `n`-th iterate of the rectangular floor continued fraction starting from `z`.
Returns `none` once the expansion has terminated (entered `ℤ[√(-d)]`). -/
def rectOrbit (d : ℕ) (z : RectElem) : ℕ → Option RectElem
  | 0 => some z
  | n + 1 =>
    match rectOrbit d z n with
    | none => none
    | some w => rectStep d w

/-- The rectangular floor continued fraction of `z` terminates in finitely many steps. -/
def RectTerminates (d : ℕ) (z : RectElem) : Prop :=
  ∃ n : ℕ, rectOrbit d z n = none

/-- The rectangular floor continued fraction of `z` never terminates. -/
def RectInfinite (d : ℕ) (z : RectElem) : Prop :=
  ∀ n : ℕ, (rectOrbit d z n).isSome

/-- The constant-digit Möbius map `M_d(z) = 1 / (z + √(-d))` on `ℚ(√(-d))`,
matching `rectStep d` whenever `rectFloor z = (0, -1)` and `z ≠ -√(-d)`. -/
def rectTailStep (d : ℕ) (z : RectElem) : RectElem :=
  rectInv d ⟨z.s, z.t + 1⟩

/-- Canonical complex embedding `s + t √d · i ∈ ℂ` for `d ≥ 1`. -/
noncomputable def rectToComplex (d : ℕ) (z : RectElem) : ℂ :=
  (z.s : ℂ) + (z.t : ℂ) * ((Real.sqrt (d : ℝ) : ℂ) * Complex.I)

/-- Attracting complex fixed point `z* = i (√(d - 4) - √d) / 2` of `z ↦ 1 / (z + √(-d))`
for `d ≥ 5`. -/
noncomputable def rectAttractPoint (d : ℕ) : ℂ :=
  (((Real.sqrt ((d : ℝ) - 4) - Real.sqrt (d : ℝ)) / 2 : ℝ) : ℂ) * Complex.I

/-- Repelling complex fixed point `z_r = i (-√(d - 4) - √d) / 2` of `z ↦ 1 / (z + √(-d))`
for `d ≥ 5`. -/
noncomputable def rectRepelPoint (d : ℕ) : ℂ :=
  (((-Real.sqrt ((d : ℝ) - 4) - Real.sqrt (d : ℝ)) / 2 : ℝ) : ℂ) * Complex.I

/-- Parabolic coordinate image `-i + 1 / u` in the `(1, 2 i)` basis for `d = 4`. -/
def parabolicPoint (u : RectElem) : RectElem :=
  ⟨u.s / rectNorm 4 u, -1 / 2 - u.t / rectNorm 4 u⟩

/-! ## Oblique Half-Integral Basis `(1, (-1 + √(-(4c - 1)))/2)` -/

/-- An element `s + t τ` of `ℚ(√(-(4c - 1)))` in the oblique `ℤ`-basis `(1, τ)`
where `τ = (-1 + √(-(4c - 1))) / 2` satisfies `τ² = -τ - c` and `τ̄ = -1 - τ`.
In particular `c = 1` gives discriminant `-3`, `c = 2` gives discriminant `-7`,
and `c = 3` gives discriminant `-11`. -/
structure ObliqueElem where
  /-- Rational coefficient of `1`. -/
  s : ℚ
  /-- Rational coefficient of `τ`. -/
  t : ℚ
  deriving DecidableEq, Repr

/-- Coordinate floor `(⌊s⌋, ⌊t⌋) ∈ ℤ × ℤ` in the oblique basis `(1, τ)`. -/
def obliqueFloor (z : ObliqueElem) : ℤ × ℤ :=
  (⌊z.s⌋, ⌊z.t⌋)

/-- Coordinate fractional part `z - floor(z)` in the oblique basis `(1, τ)`. -/
def obliqueFrac (z : ObliqueElem) : ObliqueElem :=
  ⟨z.s - (⌊z.s⌋ : ℚ), z.t - (⌊z.t⌋ : ℚ)⟩

/-- Field norm `N_c(s + t τ) = s² - s t + c t²` for `τ² = -τ - c`. -/
def obliqueNorm (c : ℕ) (z : ObliqueElem) : ℚ :=
  z.s ^ 2 - z.s * z.t + (c : ℚ) * z.t ^ 2

/-- Field reciprocal `(s + t τ)⁻¹ = ((s - t) - t τ) / (s² - s t + c t²)`. -/
def obliqueInv (c : ℕ) (z : ObliqueElem) : ObliqueElem :=
  ⟨(z.s - z.t) / obliqueNorm c z, -z.t / obliqueNorm c z⟩

/-- One step of the oblique floor continued fraction `z ↦ 1 / (z - floor(z))`.
Returns `none` iff `z ∈ ℤ[τ]` (zero fractional remainder). -/
def obliqueStep (c : ℕ) (z : ObliqueElem) : Option ObliqueElem :=
  let w := obliqueFrac z
  if w = ⟨0, 0⟩ then none else some (obliqueInv c w)

/-- The `n`-th iterate of the oblique floor continued fraction starting from `z`. -/
def obliqueOrbit (c : ℕ) (z : ObliqueElem) : ℕ → Option ObliqueElem
  | 0 => some z
  | n + 1 =>
    match obliqueOrbit c z n with
    | none => none
    | some w => obliqueStep c w

/-- The oblique floor continued fraction of `z` terminates in finitely many steps. -/
def ObliqueTerminates (c : ℕ) (z : ObliqueElem) : Prop :=
  ∃ n : ℕ, obliqueOrbit c z n = none

/-- The oblique floor continued fraction of `z` never terminates. -/
def ObliqueInfinite (c : ℕ) (z : ObliqueElem) : Prop :=
  ∀ n : ℕ, (obliqueOrbit c z n).isSome

/-- Canonical complex embedding `s + t (-1 + √(4c - 1) · i) / 2 ∈ ℂ` for `c ≥ 1`. -/
noncomputable def obliqueToComplex (c : ℕ) (z : ObliqueElem) : ℂ :=
  (z.s : ℂ) + (z.t : ℂ) * (((-1 : ℂ) + (Real.sqrt (4 * (c : ℝ) - 1) : ℂ) * Complex.I) / 2)

/-! ## Compared Theorems (15 Theorems) -/

/-- Under `rectToComplex`, every non-terminating step of `rectStep d` equals `1 / (z - floor(z))`. -/
theorem rectToComplex_rectStep {d : ℕ} (hd : 1 ≤ d) {z z' : RectElem}
    (hstep : rectStep d z = some z') :
    rectToComplex d z' =
      (rectToComplex d z -
        (((rectFloor z).1 : ℂ) +
          ((rectFloor z).2 : ℂ) * ((Real.sqrt (d : ℝ) : ℂ) * Complex.I)))⁻¹ := by
  sorry

/-- Under `obliqueToComplex`, every non-terminating step of `obliqueStep c` equals
`1 / (z - floor(z))`. -/
theorem obliqueToComplex_obliqueStep {c : ℕ} (hc : 1 ≤ c) {z z' : ObliqueElem}
    (hstep : obliqueStep c z = some z') :
    obliqueToComplex c z' =
      (obliqueToComplex c z -
        (((obliqueFloor z).1 : ℂ) +
          ((obliqueFloor z).2 : ℂ) *
            (((-1 : ℂ) + (Real.sqrt (4 * (c : ℝ) - 1) : ℂ) * Complex.I) / 2)))⁻¹ := by
  sorry

/-- Any purely real rational point `z = s + 0 √(-d)` terminates in finitely many steps. -/
theorem rectTerminates_of_real (d : ℕ) (s : ℚ) : RectTerminates d ⟨s, 0⟩ := by
  sorry

/-- For every integer `d ≥ 1` and every `z ∈ ℚ(√(-d))`, the rectangular floor continued fraction
over `ℤ[√(-d)]` either terminates in finitely many steps or eventually produces only the constant
digit `-√(-d)` (coordinate floor `(0, -1)`). -/
theorem rect_eventually_constant_digit (d : ℕ) (hd : 1 ≤ d) (z₀ : RectElem) :
    RectTerminates d z₀ ∨
      ∃ N : ℕ, ∀ n ≥ N, ∃ w : RectElem, rectOrbit d z₀ n = some w ∧ rectFloor w = (0, -1) := by
  sorry

/-- Standalone two-way periodicity characterization of the elliptic constant-digit Möbius map
`M_d(z) = 1 / (z + √(-d))` for `d ∈ {1, 2, 3}`, explicitly excluding forward poles `-√(-d)`. -/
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
  sorry

/-- Complete classification of rectangular floor continued fractions for `d ∈ {1, 2, 3}`. -/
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
  sorry

/-- Explicit infinite families of pairwise disjoint elliptic cycles for `d = 1, 2, 3`,
including the disjoint `d = 1` 3-cycles starting at `3/4 - i/2` and `2/3 - i/2`. -/
theorem rect_elliptic_infinitely_many_disjoint_cycles :
    (rectOrbit 1 ⟨3 / 4, -1 / 2⟩ 1 = some ⟨12 / 13, -8 / 13⟩ ∧
     rectOrbit 1 ⟨3 / 4, -1 / 2⟩ 2 = some ⟨12 / 13, -5 / 13⟩ ∧
     rectOrbit 1 ⟨3 / 4, -1 / 2⟩ 3 = some ⟨3 / 4, -1 / 2⟩ ∧
     rectOrbit 1 ⟨2 / 3, -1 / 2⟩ 1 = some ⟨24 / 25, -18 / 25⟩ ∧
     rectOrbit 1 ⟨2 / 3, -1 / 2⟩ 2 = some ⟨24 / 25, -7 / 25⟩ ∧
     rectOrbit 1 ⟨2 / 3, -1 / 2⟩ 3 = some ⟨2 / 3, -1 / 2⟩) ∧
    (∀ s : ℚ, 1 / 2 < s → s < 3 / 4 →
      rectOrbit 1 ⟨s, -1 / 2⟩ 3 = some ⟨s, -1 / 2⟩ ∧
      rectOrbit 1 ⟨s, -1 / 2⟩ 1 ≠ some ⟨s, -1 / 2⟩ ∧
      ∀ s' : ℚ, 1 / 2 < s' → s' < 3 / 4 → s' ≠ s →
        ∀ k : ℕ, k < 3 → rectOrbit 1 ⟨s, -1 / 2⟩ k ≠ some ⟨s', -1 / 2⟩) ∧
    (∀ s : ℚ, 3 / 4 < s → s < 1 →
      rectOrbit 2 ⟨s, -1 / 2⟩ 4 = some ⟨s, -1 / 2⟩ ∧
      rectOrbit 2 ⟨s, -1 / 2⟩ 2 ≠ some ⟨s, -1 / 2⟩ ∧
      ∀ s' : ℚ, 3 / 4 < s' → s' < 1 → s' ≠ s →
        ∀ k : ℕ, k < 4 → rectOrbit 2 ⟨s, -1 / 2⟩ k ≠ some ⟨s', -1 / 2⟩) ∧
    (∀ s : ℚ, 1 / 2 < s → s < 1 →
      rectOrbit 3 ⟨s, -1 / 2⟩ 6 = some ⟨s, -1 / 2⟩ ∧
      rectOrbit 3 ⟨s, -1 / 2⟩ 2 ≠ some ⟨s, -1 / 2⟩ ∧
      rectOrbit 3 ⟨s, -1 / 2⟩ 3 ≠ some ⟨s, -1 / 2⟩ ∧
      ∀ s' : ℚ, 1 / 2 < s' → s' < 1 → s' ≠ s →
        ∀ k : ℕ, k < 6 → rectOrbit 3 ⟨s, -1 / 2⟩ k ≠ some ⟨s', -1 / 2⟩) := by
  sorry

/-- Forward invariance of the parabolic half-strip `u.s ≥ 0 ∧ u.t < -1/2` (`Re u ≥ 0 ∧ Im u < -1`)
at `d = 4`. -/
theorem rect_parabolic_half_strip_invariant (u : RectElem) (hs : 0 ≤ u.s) (ht : u.t < -1 / 2) :
    rectFloor (parabolicPoint u) = (0, -1) ∧
    rectStep 4 (parabolicPoint u) = some (parabolicPoint ⟨u.s, u.t - 1 / 2⟩) ∧
    0 ≤ (⟨u.s, u.t - 1 / 2⟩ : RectElem).s ∧
    (⟨u.s, u.t - 1 / 2⟩ : RectElem).t < -1 / 2 := by
  sorry

/-- Complete parabolic trichotomy for `d = 4`. -/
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
  sorry

/-- Explicit linear-denominator parabolic witness at `d = 4`: `z = -i/2 = ⟨0, -1/4⟩`. -/
theorem rect_parabolic_linear_denom_witness (n : ℕ) :
    rectOrbit 4 ⟨0, -1 / 4⟩ n = some ⟨0, -((n + 1 : ℚ) / (2 * (n + 2)))⟩ ∧
    (-((n + 1 : ℚ) / (2 * (n + 2)))).den ≤ 2 * (n + 2) := by
  sorry

/-- Independent hyperbolic invariant trap strip `0 ≤ z.s < 1 ∧ -1/2 ≤ z.t < 0` for `d ≥ 5`. -/
theorem rect_hyperbolic_strip_invariant (d : ℕ) (hd : 5 ≤ d) (z : RectElem)
    (hs0 : 0 ≤ z.s) (hs1 : z.s < 1) (ht0 : -1 / 2 ≤ z.t) (ht1 : z.t < 0) :
    rectFloor z = (0, -1) ∧
    ∃ z' : RectElem, rectStep d z = some z' ∧
      0 ≤ z'.s ∧ z'.s < 1 ∧ -1 / 2 ≤ z'.t ∧ z'.t < 0 := by
  sorry

/-- Complete hyperbolic classification and convergence to `z* = i (√(d - 4) - √d) / 2` for `d ≥ 5`. -/
theorem rect_hyperbolic_convergence (d : ℕ) (hd : 5 ≤ d) (z : RectElem) :
    (∀ w : RectElem, rectTailStep d w ≠ w) ∧
    (RectTerminates d z ∨
      ∃ N : ℕ,
        (∀ n ≥ N, ∃ w : RectElem, rectOrbit d z n = some w ∧ rectFloor w = (0, -1)) ∧
        (∀ m n : ℕ, N ≤ m → N ≤ n → m ≠ n → rectOrbit d z m ≠ rectOrbit d z n) ∧
        Filter.Tendsto
          (fun n => rectToComplex d ((rectOrbit d z n).getD ⟨0, 0⟩))
          Filter.atTop (nhds (rectAttractPoint d))) := by
  sorry

/-- Universal termination for the oblique floor continued fraction over `ℤ[(-1 + √(-7))/2]` (`c = 2`). -/
theorem oblique_d7_universal_termination (z₀ : ObliqueElem) : ObliqueTerminates 2 z₀ := by
  sorry

/-- Universal termination for the oblique floor continued fraction over `ℤ[(-1 + √(-3))/2]` (`c = 1`). -/
theorem oblique_d3_universal_termination (z₀ : ObliqueElem) : ObliqueTerminates 1 z₀ := by
  sorry

/-- Explicit non-terminating 6-cycle for the oblique floor continued fraction over
`ℤ[(-1 + √(-11))/2]` (`c = 3`), starting at `(-1 - 6 τ) / 10 = ⟨-1/10, -3/5⟩`. -/
theorem oblique_d11_six_cycle :
    let z0 : ObliqueElem := ⟨-1 / 10, -3 / 5⟩
    obliqueOrbit 3 z0 1 = some ⟨50 / 93, -40 / 93⟩ ∧
    obliqueOrbit 3 z0 2 = some ⟨-3 / 89, -53 / 89⟩ ∧
    obliqueOrbit 3 z0 3 = some ⟨25 / 46, -9 / 23⟩ ∧
    obliqueOrbit 3 z0 4 = some ⟨-2 / 33, -56 / 99⟩ ∧
    obliqueOrbit 3 z0 5 = some ⟨50 / 103, -43 / 103⟩ ∧
    obliqueOrbit 3 z0 6 = some z0 ∧
    (∀ k : ℕ, obliqueOrbit 3 z0 (6 * k) = some z0) ∧
    ¬ ObliqueTerminates 3 z0 := by
  sorry

end FloorCFQuadraticOrders
