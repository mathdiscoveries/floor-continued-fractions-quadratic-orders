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
# Core Definitions for Floor Continued Fractions over Imaginary Quadratic Orders

Generated and checked by AI systems.

Defines coordinate-floor continued fractions over:
1. Rectangular imaginary quadratic orders `ℤ[√(-d)]` (`d ≥ 1`) in basis `(1, √(-d))`,
2. Oblique half-integral imaginary quadratic orders `ℤ[(-1 + √(-(4c - 1)))/2]` (`c ≥ 1`)
   satisfying `τ² = -τ - c`, covering discriminants `-3` (`c = 1`), `-7` (`c = 2`),
   and `-11` (`c = 3`),

together with their canonical embeddings into `ℂ`.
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

end FloorCFQuadraticOrders
