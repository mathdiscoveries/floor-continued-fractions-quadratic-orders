/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FloorCFQuadraticOrders.RectDescent

import Mathlib.Tactic

/-!
# Oblique Half-Integral Floor Continued Fractions (`Δ = -3, -7, -11`)

Generated and checked by AI systems.

Proves universal termination and sharpness for coordinate-floor continued fractions in the
oblique basis `(1, τ)` where `τ = (-1 + √(-(4c - 1))) / 2` satisfies `τ² = -τ - c`:
1. **`c = 2` (discriminant `-7`, `ℤ[(-1 + √(-7))/2]`):** Every `z ∈ ℚ(√(-7))` terminates in
   finitely many steps via the positive piecewise integer potential
   `P = H (1 + N(s, t) + 2 t - max(s, 0))` and a 7-branch affine triangle analysis.
2. **`c = 1` (discriminant `-3`, `ℤ[(-1 + √(-3))/2]`):** Every `z ∈ ℚ(√(-3))` terminates in
   finitely many steps via direct norm descent `x² - x y + y² < 1` on `[0, 1)²`.
3. **`c = 3` (discriminant `-11`, `ℤ[(-1 + √(-11))/2]`):** Explicit non-terminating 6-cycle
   starting at `(-1 - 6 τ) / 10 = ⟨-1/10, -3/5⟩`, showing discriminant `-7` is sharp in this
   oblique basis.
-/

@[expose] public section

namespace FloorCFQuadraticOrders

/-! ## Basic Oblique Orbit Utilities and Real-Tail Termination -/

lemma obliqueOrbit_add (c : ℕ) (z : ObliqueElem) (m : ℕ) :
    ∀ n : ℕ, obliqueOrbit c z (m + n) =
      match obliqueOrbit c z m with
      | none => none
      | some w => obliqueOrbit c w n
  | 0 => by cases h : obliqueOrbit c z m <;> simp [obliqueOrbit]
  | n + 1 => by
    rw [← Nat.add_assoc]
    simp only [obliqueOrbit]
    rw [obliqueOrbit_add c z m n]
    cases obliqueOrbit c z m with
    | none => rfl
    | some w => rfl

lemma obliqueTerminates_iff_not_infinite (c : ℕ) (z : ObliqueElem) :
    ObliqueTerminates c z ↔ ¬ ObliqueInfinite c z := by
  unfold ObliqueTerminates ObliqueInfinite
  constructor
  · rintro ⟨n, hn⟩ hinf
    have := hinf n
    rw [hn] at this
    simp at this
  · intro hnot
    by_contra hnone
    apply hnot
    intro n
    cases h : obliqueOrbit c z n with
    | none => exact False.elim (hnone ⟨n, h⟩)
    | some _ => rfl

lemma obliqueFrac_bounds (z : ObliqueElem) :
    0 ≤ (obliqueFrac z).s ∧ (obliqueFrac z).s < 1 ∧
    0 ≤ (obliqueFrac z).t ∧ (obliqueFrac z).t < 1 := by
  unfold obliqueFrac
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [Int.floor_le z.s]
  · linarith [Int.lt_floor_add_one z.s]
  · linarith [Int.floor_le z.t]
  · linarith [Int.lt_floor_add_one z.t]

lemma obliqueNorm_obliqueInv {c : ℕ} (hc : 1 ≤ c) {z : ObliqueElem} (hz : z ≠ ⟨0, 0⟩) :
    obliqueNorm c (obliqueInv c z) = (obliqueNorm c z)⁻¹ := by
  have hN : obliqueNorm c z ≠ 0 := ne_of_gt (obliqueNorm_pos hc hz)
  simp only [obliqueInv]
  generalize hNdef : obliqueNorm c z = N at hN ⊢
  simp only [obliqueNorm] at hNdef ⊢
  field_simp
  subst hNdef
  ring

lemma obliqueInv_inv {c : ℕ} (hc : 1 ≤ c) {z : ObliqueElem} (hz : z ≠ ⟨0, 0⟩) :
    obliqueInv c (obliqueInv c z) = z := by
  have hN : obliqueNorm c z ≠ 0 := ne_of_gt (obliqueNorm_pos hc hz)
  have hNinv := obliqueNorm_obliqueInv hc hz
  refine ObliqueElem.ext ?_ ?_
  · change ((obliqueInv c z).s - (obliqueInv c z).t) / obliqueNorm c (obliqueInv c z) = z.s
    rw [hNinv]
    simp only [obliqueInv]
    field_simp [hN]
    try ring
  · change -(obliqueInv c z).t / obliqueNorm c (obliqueInv c z) = z.t
    rw [hNinv]
    simp only [obliqueInv]
    field_simp [hN]

lemma obliqueTerminates_of_real_aux (c : ℕ) :
    ∀ (q : ℕ) (s : ℚ), s.den ≤ q → ObliqueTerminates c ⟨s, 0⟩
  | 0, s, hq => absurd s.den_pos (by omega)
  | q + 1, s, hq => by
    by_cases hx : s - (⌊s⌋ : ℚ) = 0
    · refine ⟨1, ?_⟩
      simp [obliqueOrbit, obliqueStep, obliqueFrac, hx]
    · have hlt : ((s - (⌊s⌋ : ℚ))⁻¹).den < s.den := rat_inv_fract_den_lt s hx
      have hle : ((s - (⌊s⌋ : ℚ))⁻¹).den ≤ q := by omega
      rcases obliqueTerminates_of_real_aux c q ((s - (⌊s⌋ : ℚ))⁻¹) hle with ⟨n, hn⟩
      refine ⟨n + 1, ?_⟩
      have hstep : obliqueStep c ⟨s, 0⟩ = some ⟨(s - (⌊s⌋ : ℚ))⁻¹, 0⟩ := by
        unfold obliqueStep obliqueFrac obliqueInv obliqueNorm
        simp only [Int.floor_zero, Int.cast_zero, sub_zero, ObliqueElem.mk.injEq, and_true, hx,
          ↓reduceIte, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
          neg_zero, zero_div, Option.some.injEq]
        field_simp [hx]
      have hadd := obliqueOrbit_add c ⟨s, 0⟩ 1 n
      rw [Nat.add_comm, hadd]
      simpa [obliqueOrbit, hstep] using hn

/-- Any purely real rational point `z = s + 0 τ` terminates under `obliqueOrbit c`. -/
theorem obliqueTerminates_of_real (c : ℕ) (s : ℚ) : ObliqueTerminates c ⟨s, 0⟩ :=
  obliqueTerminates_of_real_aux c s.den s le_rfl

/-! ## Uncancelled Integral Pair Recurrence in `ℤ[τ]` (`τ² = -τ - c`) -/

/-- Multiplication in `ℤ[τ]` where `τ² = -τ - c`. -/
def obliqueIntMul (c : ℕ) (u v : ℤ × ℤ) : ℤ × ℤ :=
  (u.1 * v.1 - (c : ℤ) * u.2 * v.2, u.1 * v.2 + u.2 * v.1 - u.2 * v.2)

/-- Integer norm `a² - a b + c b²` on `ℤ[τ]`. -/
def obliqueIntNorm (c : ℕ) (u : ℤ × ℤ) : ℤ :=
  u.1 ^ 2 - u.1 * u.2 + (c : ℤ) * u.2 ^ 2

/-- First numerator coordinate of `A * conj(B)` in `ℤ[τ]` (`conj(b₁, b₂) = (b₁ - b₂, -b₂)`). -/
def obliqueIntNumS (c : ℕ) (A B : ℤ × ℤ) : ℤ :=
  A.1 * (B.1 - B.2) + (c : ℤ) * A.2 * B.2

/-- Second numerator coordinate of `A * conj(B)` in `ℤ[τ]`. -/
def obliqueIntNumT (A B : ℤ × ℤ) : ℤ :=
  A.2 * B.1 - A.1 * B.2

/-- Quotient `A / B ∈ ℚ(τ)` for `A, B ∈ ℤ[τ]`. -/
def obliqueIntDiv (c : ℕ) (A B : ℤ × ℤ) : ObliqueElem :=
  ⟨(obliqueIntNumS c A B : ℚ) / (obliqueIntNorm c B : ℚ),
   (obliqueIntNumT A B : ℚ) / (obliqueIntNorm c B : ℚ)⟩

/-- Initial integral representation `(A₀, B₀)` of `z₀ ∈ ℚ(τ)` with `B₀ = (q, 0)`. -/
def obliqueInitPair (z : ObliqueElem) : (ℤ × ℤ) × (ℤ × ℤ) :=
  ((z.s.num * (z.t.den : ℤ), z.t.num * (z.s.den : ℤ)), ((z.s.den : ℤ) * (z.t.den : ℤ), 0))

/-- One uncancelled step `(A, B) ↦ (B, A - g B)` where `g = floor(A / B)`. -/
def obliquePairStep (c : ℕ) (p : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) :=
  let A := p.1
  let B := p.2
  let g := obliqueFloor (obliqueIntDiv c A B)
  let gB := obliqueIntMul c g B
  (B, (A.1 - gB.1, A.2 - gB.2))

/-- The `n`-th integral pair `(A_n, B_n)` along the oblique expansion of `z₀`. -/
def obliquePairSeq (c : ℕ) (z : ObliqueElem) : ℕ → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => obliqueInitPair z
  | n + 1 => obliquePairStep c (obliquePairSeq c z n)

lemma obliqueIntNorm_init_pos (c : ℕ) (z : ObliqueElem) :
    0 < obliqueIntNorm c (obliqueInitPair z).2 := by
  unfold obliqueIntNorm obliqueInitPair
  have h1 : (0 : ℤ) < (z.s.den : ℤ) := by exact_mod_cast z.s.den_pos
  have h2 : (0 : ℤ) < (z.t.den : ℤ) := by exact_mod_cast z.t.den_pos
  have hprod : (0 : ℤ) < (z.s.den : ℤ) * (z.t.den : ℤ) := mul_pos h1 h2
  nlinarith

lemma obliqueIntDiv_init (c : ℕ) (z : ObliqueElem) :
    obliqueIntDiv c (obliqueInitPair z).1 (obliqueInitPair z).2 = z := by
  cases z with
  | mk s t =>
    unfold obliqueIntDiv obliqueIntNumS obliqueIntNumT obliqueIntNorm obliqueInitPair
    have h1 : (s.den : ℚ) ≠ 0 := by exact_mod_cast s.den_nz
    have h2 : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_nz
    have hs : (s.num : ℚ) = s * (s.den : ℚ) := by
      have h := Rat.num_div_den s
      calc (s.num : ℚ) = ((s.num : ℚ) / (s.den : ℚ)) * (s.den : ℚ) := by field_simp [h1]
        _ = s * (s.den : ℚ) := by rw [h]
    have ht : (t.num : ℚ) = t * (t.den : ℚ) := by
      have h := Rat.num_div_den t
      calc (t.num : ℚ) = ((t.num : ℚ) / (t.den : ℚ)) * (t.den : ℚ) := by field_simp [h2]
        _ = t * (t.den : ℚ) := by rw [h]
    simp only [ObliqueElem.mk.injEq]
    constructor
    · push_cast; rw [hs, ht]; field_simp [h1, h2]; try ring
    · push_cast; rw [hs, ht]; field_simp [h1, h2]; try ring

lemma obliqueIntDiv_norm_identity (c : ℕ) (A B : ℤ × ℤ) (hB : obliqueIntNorm c B ≠ 0) :
    (obliqueIntNorm c B : ℚ) * obliqueNorm c (obliqueIntDiv c A B) = (obliqueIntNorm c A : ℚ) := by
  have hBq : (obliqueIntNorm c B : ℚ) ≠ 0 := by exact_mod_cast hB
  have hdef : (obliqueIntNorm c B : ℚ) =
      (B.1 : ℚ) ^ 2 - (B.1 : ℚ) * (B.2 : ℚ) + (c : ℚ) * (B.2 : ℚ) ^ 2 := by
    unfold obliqueIntNorm; push_cast; ring
  have hA : (obliqueIntNorm c A : ℚ) =
      (A.1 : ℚ) ^ 2 - (A.1 : ℚ) * (A.2 : ℚ) + (c : ℚ) * (A.2 : ℚ) ^ 2 := by
    unfold obliqueIntNorm; push_cast; ring
  have hS : (obliqueIntNumS c A B : ℚ) =
      (A.1 : ℚ) * ((B.1 : ℚ) - (B.2 : ℚ)) + (c : ℚ) * (A.2 : ℚ) * (B.2 : ℚ) := by
    unfold obliqueIntNumS; push_cast; ring
  have hT : (obliqueIntNumT A B : ℚ) = (A.2 : ℚ) * (B.1 : ℚ) - (A.1 : ℚ) * (B.2 : ℚ) := by
    unfold obliqueIntNumT; push_cast; ring
  unfold obliqueNorm obliqueIntDiv
  dsimp only
  rw [hS, hT, hA]
  generalize (obliqueIntNorm c B : ℚ) = N at hBq hdef ⊢
  field_simp
  subst hdef
  ring

lemma obliquePairStep_props {c : ℕ} (hc : 1 ≤ c) {A B : ℤ × ℤ} (hB : 0 < obliqueIntNorm c B)
    (hw : obliqueFrac (obliqueIntDiv c A B) ≠ ⟨0, 0⟩) :
    let p' := obliquePairStep c (A, B)
    0 < obliqueIntNorm c p'.2 ∧
    (obliqueIntNorm c p'.2 : ℚ) =
      (obliqueIntNorm c B : ℚ) * obliqueNorm c (obliqueFrac (obliqueIntDiv c A B)) ∧
    obliqueIntDiv c p'.1 p'.2 = obliqueInv c (obliqueFrac (obliqueIntDiv c A B)) := by
  dsimp only [obliquePairStep]
  set z := obliqueIntDiv c A B
  set g := obliqueFloor z
  set B' : ℤ × ℤ := (A.1 - (obliqueIntMul c g B).1, A.2 - (obliqueIntMul c g B).2)
  have hBq : (0 : ℚ) < (obliqueIntNorm c B : ℚ) := by exact_mod_cast hB
  have hBne : (obliqueIntNorm c B : ℚ) ≠ 0 := ne_of_gt hBq
  have hdiv_B' : obliqueIntDiv c B' B = obliqueFrac z := by
    have hB'1 : B'.1 = A.1 - (g.1 * B.1 - (c : ℤ) * g.2 * B.2) := rfl
    have hB'2 : B'.2 = A.2 - (g.1 * B.2 + g.2 * B.1 - g.2 * B.2) := rfl
    have hg1 : g.1 = ⌊z.s⌋ := rfl
    have hg2 : g.2 = ⌊z.t⌋ := rfl
    refine ObliqueElem.ext ?_ ?_
    · change (obliqueIntNumS c B' B : ℚ) / (obliqueIntNorm c B : ℚ) =
          (obliqueIntNumS c A B : ℚ) / (obliqueIntNorm c B : ℚ) - (⌊z.s⌋ : ℚ)
      have hX : obliqueIntNumS c B' B =
          obliqueIntNumS c A B - ⌊z.s⌋ * obliqueIntNorm c B := by
        rw [← hg1]
        unfold obliqueIntNumS obliqueIntNorm
        rw [hB'1, hB'2]
        ring
      rw [hX]
      push_cast
      rw [sub_div, mul_div_assoc, div_self hBne, mul_one]
    · change (obliqueIntNumT B' B : ℚ) / (obliqueIntNorm c B : ℚ) =
          (obliqueIntNumT A B : ℚ) / (obliqueIntNorm c B : ℚ) - (⌊z.t⌋ : ℚ)
      have hX : obliqueIntNumT B' B =
          obliqueIntNumT A B - ⌊z.t⌋ * obliqueIntNorm c B := by
        rw [← hg2]
        unfold obliqueIntNumT obliqueIntNorm
        rw [hB'1, hB'2]
        ring
      rw [hX]
      push_cast
      rw [sub_div, mul_div_assoc, div_self hBne, mul_one]
  have hnorm_B' :
      (obliqueIntNorm c B' : ℚ) = (obliqueIntNorm c B : ℚ) * obliqueNorm c (obliqueFrac z) := by
    have hid := obliqueIntDiv_norm_identity c B' B (ne_of_gt hB)
    rw [hdiv_B'] at hid
    exact hid.symm
  have hNw_pos : 0 < obliqueNorm c (obliqueFrac z) := obliqueNorm_pos hc hw
  have hB'_pos_q : (0 : ℚ) < (obliqueIntNorm c B' : ℚ) := by
    rw [hnorm_B']; exact mul_pos hBq hNw_pos
  have hB'_pos : 0 < obliqueIntNorm c B' := by exact_mod_cast hB'_pos_q
  have hNw_ne : obliqueNorm c (obliqueFrac z) ≠ 0 := ne_of_gt hNw_pos
  have hinv_eq : obliqueIntDiv c B B' = obliqueInv c (obliqueFrac z) := by
    have hws : (obliqueFrac z).s = (obliqueIntNumS c B' B : ℚ) / (obliqueIntNorm c B : ℚ) := by
      have := congrArg ObliqueElem.s hdiv_B'
      simpa [obliqueIntDiv] using this.symm
    have hwt : (obliqueFrac z).t = (obliqueIntNumT B' B : ℚ) / (obliqueIntNorm c B : ℚ) := by
      have := congrArg ObliqueElem.t hdiv_B'
      simpa [obliqueIntDiv] using this.symm
    unfold obliqueIntDiv obliqueInv
    rw [hws, hwt, hnorm_B']
    unfold obliqueIntNumS obliqueIntNumT
    refine ObliqueElem.ext ?_ ?_
    · push_cast; field_simp [hBne, hNw_ne]; try ring
    · push_cast; field_simp [hBne, hNw_ne]; try ring
  exact ⟨hB'_pos, hnorm_B', hinv_eq⟩

lemma obliquePairSeq_infinite_inv {c : ℕ} (hc : 1 ≤ c) {z₀ : ObliqueElem}
    (hinf : ObliqueInfinite c z₀) :
    ∀ n : ℕ,
      let p := obliquePairSeq c z₀ n
      0 < obliqueIntNorm c p.2 ∧
      obliqueOrbit c z₀ n = some (obliqueIntDiv c p.1 p.2) := by
  intro n
  induction n with
  | zero =>
    simp only [obliquePairSeq, obliqueOrbit]
    exact ⟨obliqueIntNorm_init_pos c z₀, congrArg some (obliqueIntDiv_init c z₀).symm⟩
  | succ n ih =>
    rcases ih with ⟨hBn, horb⟩
    set p := obliquePairSeq c z₀ n
    set z := obliqueIntDiv c p.1 p.2
    have hnext_some : (obliqueOrbit c z₀ (n + 1)).isSome := hinf (n + 1)
    have hstep_some : (obliqueStep c z).isSome := by
      simpa [obliqueOrbit, horb] using hnext_some
    have hw : obliqueFrac z ≠ ⟨0, 0⟩ := by
      intro h0
      simp [obliqueStep, h0] at hstep_some
    rcases obliquePairStep_props hc hBn hw with ⟨hB', _, hdiv'⟩
    refine ⟨hB', ?_⟩
    simp only [obliqueOrbit, horb, obliqueStep, hw, ↓reduceIte, obliquePairSeq]
    exact congrArg some hdiv'.symm

/-! ## Main Theorem 5: Universal Termination in `ℤ[(-1 + √(-7))/2]` (`c = 2`) -/

/-- Auxiliary piecewise quadratic potential `f(s, t) = N₂(s, t) + 2 t - max(s, 0)` for `c = 2`. -/
def obliquePotentialF (z : ObliqueElem) : ℚ :=
  obliqueNorm 2 z + 2 * z.t - max z.s 0

lemma one_add_obliquePotentialF_ge (z : ObliqueElem) :
    (3 : ℚ) / 7 ≤ 1 + obliquePotentialF z := by
  unfold obliquePotentialF obliqueNorm
  by_cases hs : z.s ≤ 0
  · rw [max_eq_right hs]
    have h1 : 0 ≤ (z.s - z.t / 2) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (z.t + 4 / 7) ^ 2 := sq_nonneg _
    nlinarith
  · push Not at hs
    rw [max_eq_left (le_of_lt hs)]
    have h1 : 0 ≤ (z.s - (z.t + 1) / 2) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (z.t + 3 / 7) ^ 2 := sq_nonneg _
    nlinarith

lemma obliquePotentialF_conj_nonpos {x y : ℚ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hy0 : 0 ≤ y) (hy1 : y < 1) :
    obliquePotentialF ⟨x - y, -y⟩ ≤ 0 := by
  unfold obliquePotentialF obliqueNorm
  dsimp only
  push_cast
  by_cases hxy : x ≤ y
  · rw [max_eq_right (by linarith : x - y ≤ 0)]
    nlinarith [mul_nonneg hx0 (sub_nonneg.2 hxy), mul_nonneg hy0 (sub_nonneg.2 hy1.le)]
  · push Not at hxy
    rw [max_eq_left (by linarith : 0 ≤ x - y)]
    nlinarith [mul_nonneg hx0 (sub_nonneg.2 hx1.le), mul_nonneg hy0 (sub_nonneg.2 hxy.le),
      mul_nonneg hy0 (sub_nonneg.2 hy1.le)]

/-- Universal termination for the oblique floor continued fraction over `ℤ[(-1 + √(-7))/2]`
(`c = 2`): every rational point `z ∈ ℚ(√(-7))` terminates in finitely many steps. -/
theorem oblique_d7_universal_termination (z₀ : ObliqueElem) : ObliqueTerminates 2 z₀ := by
  by_contra hnot
  have hinf : ObliqueInfinite 2 z₀ := by
    rw [obliqueTerminates_iff_not_infinite] at hnot
    exact not_not.mp hnot
  have hinv := obliquePairSeq_infinite_inv (c := 2) (by omega) hinf
  let A : ℕ → ℤ × ℤ := fun n => (obliquePairSeq 2 z₀ n).1
  let B : ℕ → ℤ × ℤ := fun n => (obliquePairSeq 2 z₀ n).2
  let H : ℕ → ℤ := fun n => obliqueIntNorm 2 (B n)
  let z : ℕ → ObliqueElem := fun n => obliqueIntDiv 2 (A n) (B n)
  let w : ℕ → ObliqueElem := fun n => obliqueFrac (z n)
  have hH_pos : ∀ n, 0 < H n := fun n => (hinv n).1
  have horb : ∀ n, obliqueOrbit 2 z₀ n = some (z n) := fun n => (hinv n).2
  have hw_ne : ∀ n, w n ≠ ⟨0, 0⟩ := by
    intro n h0
    have h1 := hinf (n + 1)
    have h2 : obliqueOrbit 2 z₀ (n + 1) = none := by
      simp [obliqueOrbit, horb n, obliqueStep, w, h0]
    rw [h2] at h1
    simp at h1
  have hstep_eq : ∀ n, z (n + 1) = obliqueInv 2 (w n) := by
    intro n
    have h1 := horb (n + 1)
    have h2 : obliqueOrbit 2 z₀ (n + 1) = some (obliqueInv 2 (w n)) := by
      simp [obliqueOrbit, horb n, obliqueStep, w, hw_ne n]
    exact Option.some.inj (h1.symm.trans h2)
  have hH_step : ∀ n, (H (n + 1) : ℚ) = (H n : ℚ) * obliqueNorm 2 (w n) := fun n =>
    (obliquePairStep_props (c := 2) (by omega) (hH_pos n) (hw_ne n)).2.1
  -- Step 1: For all n ≥ 1, t_n < 0, s_n ≥ t_n, y_n > 0, and s_n - t_n < N₂(s_n, t_n)
  have hz_step1 : ∀ n : ℕ,
      (z (n + 1)).t < 0 ∧
      (z (n + 1)).t ≤ (z (n + 1)).s ∧
      (z (n + 1)).s - (z (n + 1)).t < obliqueNorm 2 (z (n + 1)) := by
    intro n
    have hwb := obliqueFrac_bounds (z n)
    have hNw_pos : 0 < obliqueNorm 2 (w n) := obliqueNorm_pos (by omega) (hw_ne n)
    have ht_nonpos : (z (n + 1)).t ≤ 0 := by
      rw [hstep_eq n]; unfold obliqueInv
      have : 0 ≤ (w n).t / obliqueNorm 2 (w n) := div_nonneg hwb.2.2.1 (le_of_lt hNw_pos)
      linarith [neg_div (obliqueNorm 2 (w n)) (w n).t]
    have ht_ne0 : (z (n + 1)).t ≠ 0 := by
      intro ht0
      have hreal : z (n + 1) = ⟨(z (n + 1)).s, 0⟩ := by
        cases hz : z (n + 1); simp_all
      rcases obliqueTerminates_of_real 2 (z (n + 1)).s with ⟨m, hm⟩
      have hnone : obliqueOrbit 2 z₀ ((n + 1) + m) = none := by
        rw [obliqueOrbit_add 2 z₀ (n + 1) m, horb (n + 1), hreal]; exact hm
      exact hnot ⟨(n + 1) + m, hnone⟩
    have ht_neg : (z (n + 1)).t < 0 := lt_of_le_of_ne ht_nonpos ht_ne0
    have hs_ge_t : (z (n + 1)).t ≤ (z (n + 1)).s := by
      rw [hstep_eq n]; unfold obliqueInv
      have hdiff : ((w n).s - (w n).t) / obliqueNorm 2 (w n) - (-(w n).t / obliqueNorm 2 (w n)) =
          (w n).s / obliqueNorm 2 (w n) := by ring
      have hnn : 0 ≤ (w n).s / obliqueNorm 2 (w n) := div_nonneg hwb.1 (le_of_lt hNw_pos)
      linarith
    have hz_ne0 : z (n + 1) ≠ ⟨0, 0⟩ := by
      intro h0; have := congrArg ObliqueElem.t h0; linarith
    have hinv_back : obliqueInv 2 (z (n + 1)) = w n := by
      rw [hstep_eq n]; exact obliqueInv_inv (by omega) (hw_ne n)
    have hfirst_lt1 : ((z (n + 1)).s - (z (n + 1)).t) / obliqueNorm 2 (z (n + 1)) < 1 := by
      have hs := congrArg ObliqueElem.s hinv_back
      have h1 : (w n).s < 1 := hwb.2.1
      rw [← hs] at h1
      exact h1
    have hNz_pos : 0 < obliqueNorm 2 (z (n + 1)) := obliqueNorm_pos (by omega) hz_ne0
    have hstrict := (div_lt_one hNz_pos).mp hfirst_lt1
    exact ⟨ht_neg, hs_ge_t, hstrict⟩
  have hwt_pos : ∀ n : ℕ, 0 < (w n).t := by
    intro n
    have hwb := obliqueFrac_bounds (z n)
    have hne : (w n).t ≠ 0 := by
      intro h0
      have ht_next : (z (n + 1)).t = 0 := by
        rw [hstep_eq n]; unfold obliqueInv; simp [h0]
      linarith [(hz_step1 n).1]
    exact lt_of_le_of_ne hwb.2.2.1 (Ne.symm hne)
  -- Step 2: Positive integer potential P_n = H_n (1 + f(z_n))
  let P : ℕ → ℤ := fun n =>
    H n + obliqueIntNorm 2 (A n) + 2 * obliqueIntNumT (A n) (B n) -
      max (obliqueIntNumS 2 (A n) (B n)) 0
  have hP_val : ∀ n, (P n : ℚ) = (H n : ℚ) * (1 + obliquePotentialF (z n)) := by
    intro n
    have hHpos_q : (0 : ℚ) < (H n : ℚ) := by exact_mod_cast hH_pos n
    have hHne : (H n : ℚ) ≠ 0 := ne_of_gt hHpos_q
    have hAn : (H n : ℚ) * obliqueNorm 2 (z n) = (obliqueIntNorm 2 (A n) : ℚ) :=
      obliqueIntDiv_norm_identity 2 (A n) (B n) (ne_of_gt (hH_pos n))
    have hHs : (obliqueIntNumS 2 (A n) (B n) : ℚ) = (H n : ℚ) * (z n).s := by
      change (obliqueIntNumS 2 (A n) (B n) : ℚ) =
        (H n : ℚ) * ((obliqueIntNumS 2 (A n) (B n) : ℚ) / (H n : ℚ))
      field_simp [hHne]
    have hHt : (obliqueIntNumT (A n) (B n) : ℚ) = (H n : ℚ) * (z n).t := by
      change (obliqueIntNumT (A n) (B n) : ℚ) =
        (H n : ℚ) * ((obliqueIntNumT (A n) (B n) : ℚ) / (H n : ℚ))
      field_simp [hHne]
    have hmax : max (obliqueIntNumS 2 (A n) (B n) : ℚ) 0 =
        (H n : ℚ) * max (z n).s 0 := by
      rw [hHs, mul_max_of_nonneg _ _ (le_of_lt hHpos_q), mul_zero]
    unfold P obliquePotentialF
    push_cast
    rw [← hAn, hHt, hmax]
    ring
  have hP_pos : ∀ n, 0 < P n := by
    intro n
    have hHq : (0 : ℚ) < (H n : ℚ) := by exact_mod_cast hH_pos n
    have hf := one_add_obliquePotentialF_ge (z n)
    have hPq : (0 : ℚ) < (P n : ℚ) := by
      rw [hP_val n]; nlinarith
    exact_mod_cast hPq
  -- Step 3: Exact potential difference (P_{n+1} - P_n) = H_n * (f(conj(w_n)) - f(z_n))
  have hP_diff : ∀ n : ℕ,
      ((P (n + 1) - P n : ℤ) : ℚ) =
        (H n : ℚ) * (obliquePotentialF ⟨(w n).s - (w n).t, -(w n).t⟩ - obliquePotentialF (z n)) := by
    intro n
    have hNw_pos : 0 < obliqueNorm 2 (w n) := obliqueNorm_pos (by omega) (hw_ne n)
    have hNw_ne : obliqueNorm 2 (w n) ≠ 0 := ne_of_gt hNw_pos
    have hP1 : (P (n + 1) : ℚ) =
        (H n : ℚ) * (1 + obliquePotentialF ⟨(w n).s - (w n).t, -(w n).t⟩) := by
      rw [hP_val (n + 1), hH_step n, hstep_eq n]
      unfold obliquePotentialF
      rw [obliqueNorm_obliqueInv (by omega) (hw_ne n)]
      have hmax_step :
          obliqueNorm 2 (w n) * max ((obliqueInv 2 (w n)).s) 0 = max ((w n).s - (w n).t) 0 := by
        unfold obliqueInv
        dsimp only
        rw [mul_max_of_nonneg _ _ (le_of_lt hNw_pos), mul_zero]
        congr 1
        field_simp
      have hnorm_conj : obliqueNorm 2 ⟨(w n).s - (w n).t, -(w n).t⟩ = obliqueNorm 2 (w n) := by
        unfold obliqueNorm; ring
      have hsub1 : obliqueNorm 2 (w n) * ((obliqueInv 2 (w n)).t) = -(w n).t := by
        unfold obliqueInv; field_simp [hNw_ne]
      rw [hnorm_conj]
      calc
        (H n : ℚ) * obliqueNorm 2 (w n) *
            (1 + ((obliqueNorm 2 (w n))⁻¹ + 2 * (obliqueInv 2 (w n)).t -
              max (obliqueInv 2 (w n)).s 0))
          = (H n : ℚ) * (obliqueNorm 2 (w n) + obliqueNorm 2 (w n) * (obliqueNorm 2 (w n))⁻¹ +
              2 * (obliqueNorm 2 (w n) * (obliqueInv 2 (w n)).t) -
              obliqueNorm 2 (w n) * max (obliqueInv 2 (w n)).s 0) := by ring
        _ = (H n : ℚ) * (obliqueNorm 2 (w n) + 1 + 2 * (-(w n).t) - max ((w n).s - (w n).t) 0) := by
            rw [mul_inv_cancel₀ hNw_ne, hsub1, hmax_step]
        _ = (H n : ℚ) * (1 + (obliqueNorm 2 (w n) + 2 * -(w n).t - max ((w n).s - (w n).t) 0)) := by
            ring
    push_cast
    rw [hP1, hP_val n]
    ring
  -- Step 4: For all n ≥ 1, D_n = f(conj(w_n)) - f(z_n) ≤ 0, with D_n = 0 only on (a, k) ∈ {(0,1), (-1,1)}
  have hD_analysis : ∀ n : ℕ,
      let z1 := z (n + 1)
      let w1 := w (n + 1)
      let D := obliquePotentialF ⟨w1.s - w1.t, -w1.t⟩ - obliquePotentialF z1
      D ≤ 0 ∧
      (D = 0 →
        (⌊z1.t⌋ = -1 ∧ ⌊z1.s⌋ = -1 ∧ w1.t ≤ w1.s) ∨
        (⌊z1.t⌋ = -1 ∧ ⌊z1.s⌋ = 0 ∧ w1.s ≤ w1.t)) := by
    intro n
    set z1 := z (n + 1)
    set w1 := w (n + 1)
    set x := w1.s
    set y := w1.t
    set a : ℤ := ⌊z1.s⌋
    set k : ℤ := -⌊z1.t⌋
    set v : ℚ := -z1.t
    have hwb := obliqueFrac_bounds z1
    have hx0 : 0 ≤ x := hwb.1
    have hx1 : x < 1 := hwb.2.1
    have hy0 : 0 < y := hwt_pos (n + 1)
    have hy1 : y < 1 := hwb.2.2.2
    have hst1 := hz_step1 n
    have hv_pos : 0 < v := by linarith [hst1.1]
    have hs_eq : z1.s = (a : ℚ) + x := by
      change z1.s = (⌊z1.s⌋ : ℚ) + (z1.s - (⌊z1.s⌋ : ℚ)); ring
    have ht_eq : z1.t = -(k : ℚ) + y := by
      change z1.t = -((-⌊z1.t⌋ : ℤ) : ℚ) + (z1.t - (⌊z1.t⌋ : ℚ)); push_cast; ring
    have hk_ge1 : (1 : ℤ) ≤ k := by
      have : ⌊z1.t⌋ < 0 := Int.floor_lt.mpr (by simpa using hst1.1)
      omega
    have ha_ge_negk : -k ≤ a := by
      by_contra hlt
      have h1 : a ≤ -k - 1 := by omega
      have h1q : (a : ℚ) ≤ -(k : ℚ) - 1 := by exact_mod_cast h1
      linarith [hst1.2.1]
    have hfw_le0 : obliquePotentialF ⟨x - y, -y⟩ ≤ 0 :=
      obliquePotentialF_conj_nonpos hx0 hx1 (le_of_lt hy0) hy1
    -- Case split: v ≥ 2, or s ≥ 2, or the 7 finite (k, a) branches
    by_cases hv2 : 2 ≤ v
    · have ht2 : z1.t ≤ -2 := by linarith
      have hfz_pos : 0 < obliquePotentialF z1 := by
        unfold obliquePotentialF obliqueNorm
        push_cast
        by_cases hs0 : z1.s ≤ 0
        · rw [max_eq_right hs0]
          have hsq : 0 ≤ (z1.s - z1.t / 2) ^ 2 := sq_nonneg _
          nlinarith [mul_pos (by linarith : (0 : ℚ) < -z1.t)
            (by linarith : (0 : ℚ) < -(7 * z1.t / 4) - 2)]
        · push Not at hs0
          rw [max_eq_left (le_of_lt hs0)]
          have hsq : 0 ≤ (z1.s - (z1.t + 1) / 2) ^ 2 := sq_nonneg _
          nlinarith [mul_pos (by linarith : (0 : ℚ) < 1 - 7 * z1.t)
            (by linarith : (0 : ℚ) < -(z1.t + 1))]
      exact ⟨by linarith, fun h0 => absurd h0 (by linarith)⟩
    · by_cases hs2 : 2 ≤ z1.s
      · have hfz_pos : 0 < obliquePotentialF z1 := by
          unfold obliquePotentialF obliqueNorm
          rw [max_eq_left (by linarith : 0 ≤ z1.s)]
          have hsq : 0 ≤ (z1.t + 1 / 2) ^ 2 := sq_nonneg _
          have hst_pos : 0 ≤ -(z1.s * z1.t) := by nlinarith [hst1.1]
          nlinarith
        exact ⟨by linarith, fun h0 => absurd h0 (by linarith)⟩
      · push Not at hv2 hs2
        have hk_le2 : k ≤ 2 := by
          have hvq : (k : ℚ) - y < 2 := by linarith
          have hk3 : (k : ℚ) < 3 := by linarith
          have : k < 3 := by exact_mod_cast hk3
          omega
        have ha_le1 : a ≤ 1 := by
          have : (a : ℚ) < 2 := by linarith
          have : a < 2 := by exact_mod_cast this
          omega
        -- Resolve the 7 exact (k, a) branches
        have hD_branch :
            ∀ (az kz : ℤ), a = az → k = kz →
              (obliquePotentialF ⟨x - y, -y⟩ - obliquePotentialF z1 ≤ 0 ∧
               (obliquePotentialF ⟨x - y, -y⟩ - obliquePotentialF z1 = 0 →
                 (⌊z1.t⌋ = -1 ∧ ⌊z1.s⌋ = -1 ∧ y ≤ x) ∨
                 (⌊z1.t⌋ = -1 ∧ ⌊z1.s⌋ = 0 ∧ x ≤ y))) := by
          intro az kz haz hkz
          have hfl_t : ⌊z1.t⌋ = -kz := by omega
          have hfl_s : ⌊z1.s⌋ = az := haz
          have hs_val : z1.s = (az : ℚ) + x := by rw [hs_eq, haz]
          have ht_val : z1.t = -(kz : ℚ) + y := by rw [ht_eq, hkz]
          have hkz_cases : kz = 1 ∨ kz = 2 := by omega
          rcases hkz_cases with rfl | rfl
          · have haz_cases : az = -1 ∨ az = 0 ∨ az = 1 := by omega
            rcases haz_cases with rfl | rfl | rfl
            · -- (k = 1, a = -1): D = x - y - max(x - y, 0)
              have hmax_s : max z1.s 0 = 0 := max_eq_right (by push_cast at hs_val; linarith)
              have hD_eq : obliquePotentialF ⟨x - y, -y⟩ - obliquePotentialF z1 =
                  x - y - max (x - y) 0 := by
                unfold obliquePotentialF obliqueNorm
                rw [hmax_s, hs_val, ht_val]
                push_cast
                ring
              rw [hD_eq]
              by_cases hxy : x ≤ y
              · rw [max_eq_right (by linarith : x - y ≤ 0)]
                refine ⟨by linarith, fun h0 => Or.inl ⟨hfl_t, hfl_s, by linarith⟩⟩
              · push Not at hxy
                rw [max_eq_left (by linarith : 0 ≤ x - y)]
                refine ⟨by linarith, fun _ => Or.inl ⟨hfl_t, hfl_s, by linarith⟩⟩
            · -- (k = 1, a = 0): D = -max(x - y, 0)
              have hmax_s : max z1.s 0 = z1.s := max_eq_left (by push_cast at hs_val; linarith)
              have hD_eq : obliquePotentialF ⟨x - y, -y⟩ - obliquePotentialF z1 =
                  -max (x - y) 0 := by
                unfold obliquePotentialF obliqueNorm
                rw [hmax_s, hs_val, ht_val]
                push_cast
                ring
              rw [hD_eq]
              by_cases hxy : x ≤ y
              · rw [max_eq_right (by linarith : x - y ≤ 0)]
                refine ⟨by linarith, fun _ => Or.inr ⟨hfl_t, hfl_s, hxy⟩⟩
              · push Not at hxy
                rw [max_eq_left (by linarith : 0 ≤ x - y)]
                refine ⟨by linarith, fun h0 => absurd h0 (by linarith)⟩
            · -- (k = 1, a = 1): D = -2x + y - 1 - max(x - y, 0) < 0
              have hmax_s : max z1.s 0 = z1.s := max_eq_left (by push_cast at hs_val; linarith)
              have hD_eq : obliquePotentialF ⟨x - y, -y⟩ - obliquePotentialF z1 =
                  -2 * x + y - 1 - max (x - y) 0 := by
                unfold obliquePotentialF obliqueNorm
                rw [hmax_s, hs_val, ht_val]
                push_cast
                ring
              rw [hD_eq]
              have hmax_nn : 0 ≤ max (x - y) 0 := le_max_right _ _
              refine ⟨by linarith, fun h0 => absurd h0 (by linarith)⟩
          · have haz_cases : az = -2 ∨ az = -1 ∨ az = 0 ∨ az = 1 := by omega
            rcases haz_cases with rfl | rfl | rfl | rfl
            · -- (k = 2, a = -2): D = 2x + 2y - 4 - max(x - y, 0) < 0
              have hmax_s : max z1.s 0 = 0 := max_eq_right (by push_cast at hs_val; linarith)
              have hD_eq : obliquePotentialF ⟨x - y, -y⟩ - obliquePotentialF z1 =
                  2 * x + 2 * y - 4 - max (x - y) 0 := by
                unfold obliquePotentialF obliqueNorm
                rw [hmax_s, hs_val, ht_val]
                push_cast
                ring
              rw [hD_eq]
              have hmax_nn : 0 ≤ max (x - y) 0 := le_max_right _ _
              refine ⟨by linarith, fun h0 => absurd h0 (by linarith)⟩
            · -- (k = 2, a = -1): D = 3y - 3 - max(x - y, 0) < 0
              have hmax_s : max z1.s 0 = 0 := max_eq_right (by push_cast at hs_val; linarith)
              have hD_eq : obliquePotentialF ⟨x - y, -y⟩ - obliquePotentialF z1 =
                  3 * y - 3 - max (x - y) 0 := by
                unfold obliquePotentialF obliqueNorm
                rw [hmax_s, hs_val, ht_val]
                push_cast
                ring
              rw [hD_eq]
              have hmax_nn : 0 ≤ max (x - y) 0 := le_max_right _ _
              refine ⟨by linarith, fun h0 => absurd h0 (by linarith)⟩
            · -- (k = 2, a = 0): D = -x + 4y - 4 - max(x - y, 0) < 0
              have hmax_s : max z1.s 0 = z1.s := max_eq_left (by push_cast at hs_val; linarith)
              have hD_eq : obliquePotentialF ⟨x - y, -y⟩ - obliquePotentialF z1 =
                  -x + 4 * y - 4 - max (x - y) 0 := by
                unfold obliquePotentialF obliqueNorm
                rw [hmax_s, hs_val, ht_val]
                push_cast
                ring
              rw [hD_eq]
              have hmax_nn : 0 ≤ max (x - y) 0 := le_max_right _ _
              refine ⟨by linarith, fun h0 => absurd h0 (by linarith)⟩
            · -- (k = 2, a = 1): D = -3x + 5y - 6 - max(x - y, 0) < 0
              have hmax_s : max z1.s 0 = z1.s := max_eq_left (by push_cast at hs_val; linarith)
              have hD_eq : obliquePotentialF ⟨x - y, -y⟩ - obliquePotentialF z1 =
                  -3 * x + 5 * y - 6 - max (x - y) 0 := by
                unfold obliquePotentialF obliqueNorm
                rw [hmax_s, hs_val, ht_val]
                push_cast
                ring
              rw [hD_eq]
              have hmax_nn : 0 ≤ max (x - y) 0 := le_max_right _ _
              refine ⟨by linarith, fun h0 => absurd h0 (by linarith)⟩
        exact hD_branch a k rfl rfl
  -- Step 5: P_n stabilizes on a constant-P suffix (n ≥ N ≥ 1)
  have hP_anti : ∀ k : ℕ, (P (k + 2)).toNat ≤ (P (k + 1)).toNat := by
    intro k
    have hdiff := hP_diff (k + 1)
    have hD_le := (hD_analysis k).1
    have hHq : (0 : ℚ) < (H (k + 1) : ℚ) := by exact_mod_cast hH_pos (k + 1)
    have hle_q : ((P (k + 2) - P (k + 1) : ℤ) : ℚ) ≤ 0 := by
      rw [hdiff]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hHq) hD_le
    have hle_z : P (k + 2) - P (k + 1) ≤ 0 := by exact_mod_cast hle_q
    have hp1 := hP_pos (k + 1)
    have hp2 := hP_pos (k + 2)
    omega
  rcases exists_const_tail_of_antitone_nat ((P 1).toNat) (fun k => (P (k + 1)).toNat)
    le_rfl hP_anti with ⟨M, hM⟩
  have hD_zero_tail : ∀ k ≥ M,
      (⌊(z (k + 1)).t⌋ = -1 ∧ ⌊(z (k + 1)).s⌋ = -1 ∧ (w (k + 1)).t ≤ (w (k + 1)).s) ∨
      (⌊(z (k + 1)).t⌋ = -1 ∧ ⌊(z (k + 1)).s⌋ = 0 ∧ (w (k + 1)).s ≤ (w (k + 1)).t) := by
    intro k hk
    have hnat_eq : (P (k + 2)).toNat = (P (k + 1)).toNat := hM k hk
    have hp1 := hP_pos (k + 1)
    have hp2 := hP_pos (k + 2)
    have hPeq : P (k + 2) = P (k + 1) := by omega
    have hdiff := hP_diff (k + 1)
    have hHq : (H (k + 1) : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (hH_pos (k + 1))
    have h0q : (H (k + 1) : ℚ) *
        (obliquePotentialF ⟨(w (k + 1)).s - (w (k + 1)).t, -(w (k + 1)).t⟩ -
          obliquePotentialF (z (k + 1))) = 0 := by
      rw [← hdiff, hPeq, sub_self, Int.cast_zero]
    have hD0 := (mul_eq_zero.mp h0q).resolve_left hHq
    exact (hD_analysis k).2 hD0
  -- Find m ≥ M where (a, k) = (0, 1) (either M or M + 1)
  have hexists_a0 : ∃ m ≥ M,
      ⌊(z (m + 1)).t⌋ = -1 ∧ ⌊(z (m + 1)).s⌋ = 0 ∧ (w (m + 1)).s ≤ (w (m + 1)).t := by
    rcases hD_zero_tail M le_rfl with ⟨_, _, hyx⟩ | h01
    · -- At step M+1, s_{M+2} = (x_{M+1} - y_{M+1})/N ≥ 0, so a_{M+2} ≥ 0, forcing (0, 1)
      have hs_nn : 0 ≤ (z (M + 2)).s := by
        rw [hstep_eq (M + 1)]; unfold obliqueInv
        exact div_nonneg (by linarith) (le_of_lt (obliqueNorm_pos (by omega) (hw_ne (M + 1))))
      have hfl_nn : 0 ≤ ⌊(z (M + 2)).s⌋ := Int.floor_nonneg.mpr hs_nn
      rcases hD_zero_tail (M + 1) (Nat.le_succ M) with ⟨_, hfl_neg, _⟩ | h01
      · have hfl_neg' : ⌊(z (M + 2)).s⌋ = -1 := hfl_neg
        omega
      · exact ⟨M + 1, Nat.le_succ M, h01⟩
    · exact ⟨M, le_rfl, h01⟩
  -- Step 6: Contradiction with strict Step 1 bound s + v < N₂(s, -v)
  rcases hexists_a0 with ⟨m, hmM, hflt_m, hfls_m, hxy_m⟩
  have hflt_next : ⌊(z (m + 2)).t⌋ = -1 := by
    rcases hD_zero_tail (m + 1) (by omega) with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> exact h
  set sm := (z (m + 1)).s
  set tm := (z (m + 1)).t
  set vm := -tm
  set xm := (w (m + 1)).s
  set ym := (w (m + 1)).t
  have hsm_eq : sm = xm := by
    change (z (m + 1)).s = (z (m + 1)).s - (⌊(z (m + 1)).s⌋ : ℚ)
    rw [hfls_m]; simp
  have hvm_eq : vm = 1 - ym := by
    change -(z (m + 1)).t = 1 - ((z (m + 1)).t - (⌊(z (m + 1)).t⌋ : ℚ))
    rw [hflt_m]; push_cast; ring
  have hxm_nn : 0 ≤ xm := (obliqueFrac_bounds (z (m + 1))).1
  have hym_pos : 0 < ym := hwt_pos (m + 1)
  have hNw_pos : 0 < obliqueNorm 2 (w (m + 1)) := obliqueNorm_pos (by omega) (hw_ne (m + 1))
  -- From ⌊t_{m+2}⌋ = -1, we get -1 ≤ t_{m+2} = -ym / N₂(w_{m+1}), so ym ≤ N₂(w_{m+1})
  have ht_next_ge : -1 ≤ (z (m + 2)).t := by
    have := Int.floor_le (z (m + 2)).t
    rw [hflt_next] at this
    simpa using this
  have hNw_ge_ym : ym ≤ obliqueNorm 2 (w (m + 1)) := by
    rw [hstep_eq (m + 1)] at ht_next_ge
    unfold obliqueInv at ht_next_ge
    have h1 : -ym / obliqueNorm 2 (w (m + 1)) ≥ -1 := ht_next_ge
    rw [ge_iff_le, le_div_iff₀ hNw_pos] at h1
    linarith
  -- Since 0 ≤ xm ≤ ym, N₂(w_{m+1}) = xm(xm - ym) + 2 ym² ≤ 2 ym²
  have hxy : xm ≤ ym := hxy_m
  have hNw_le : obliqueNorm 2 (w (m + 1)) ≤ 2 * ym ^ 2 := by
    unfold obliqueNorm
    change xm ^ 2 - xm * ym + (2 : ℚ) * ym ^ 2 ≤ 2 * ym ^ 2
    nlinarith
  have hym_ge_half : 1 / 2 ≤ ym := by nlinarith
  have hvm_le_half : vm ≤ 1 / 2 := by linarith
  have hsm_nn : 0 ≤ sm := by linarith
  have hsm_le : sm + vm ≤ 1 := by linarith
  have hvm_pos : 0 < vm := by linarith [(hz_step1 m).1]
  have hcontra : obliqueNorm 2 (z (m + 1)) ≤ sm + vm := by
    unfold obliqueNorm
    change sm ^ 2 - sm * tm + (2 : ℚ) * tm ^ 2 ≤ sm + vm
    have htm : tm = -vm := by linarith
    rw [htm]
    have hident : sm ^ 2 - sm * (-vm) + 2 * (-vm) ^ 2 - (sm + vm) =
        sm * (sm + vm - 1) + vm * (2 * vm - 1) := by ring
    nlinarith
  have hstrict := (hz_step1 m).2.2
  linarith

/-! ## Main Theorem 6: Universal Termination in `ℤ[(-1 + √(-3))/2]` (`c = 1`) -/

/-- Universal termination for the oblique floor continued fraction over `ℤ[(-1 + √(-3))/2]`
(`c = 1`): every fractional remainder has `N₁(x, y) = x² - x y + y² < 1`, giving strict integer
height descent `H_{n+1} < H_n` at every step. -/
theorem oblique_d3_universal_termination (z₀ : ObliqueElem) : ObliqueTerminates 1 z₀ := by
  by_contra hnot
  have hinf : ObliqueInfinite 1 z₀ := by
    rw [obliqueTerminates_iff_not_infinite] at hnot
    exact not_not.mp hnot
  have hinv := obliquePairSeq_infinite_inv (c := 1) le_rfl hinf
  let H : ℕ → ℤ := fun n => obliqueIntNorm 1 (obliquePairSeq 1 z₀ n).2
  have hH_pos : ∀ n, 0 < H n := fun n => (hinv n).1
  have hH_strict : ∀ n, H (n + 1) < H n := by
    intro n
    set p := obliquePairSeq 1 z₀ n
    set z := obliqueIntDiv 1 p.1 p.2
    have hw_ne : obliqueFrac z ≠ ⟨0, 0⟩ := by
      intro h0
      have h1 := hinf (n + 1)
      have h0' : obliqueFrac (obliqueIntDiv 1 (obliquePairSeq 1 z₀ n).1
          (obliquePairSeq 1 z₀ n).2) = ⟨0, 0⟩ := h0
      have h2 : obliqueOrbit 1 z₀ (n + 1) = none := by
        simp [obliqueOrbit, (hinv n).2, obliqueStep, h0']
      rw [h2] at h1
      simp at h1
    have hstep := (obliquePairStep_props (c := 1) le_rfl (hH_pos n) hw_ne).2.1
    have hwb := obliqueFrac_bounds z
    have hN_lt1 : obliqueNorm 1 (obliqueFrac z) < 1 := by
      unfold obliqueNorm
      set x := (obliqueFrac z).s
      set y := (obliqueFrac z).t
      have hx0 : 0 ≤ x := hwb.1
      have hx1 : x < 1 := hwb.2.1
      have hy0 : 0 ≤ y := hwb.2.2.1
      have hy1 : y < 1 := hwb.2.2.2
      change x ^ 2 - x * y + (1 : ℚ) * y ^ 2 < 1
      by_cases hxy : x ≤ y
      · nlinarith
      · nlinarith
    have hHq : (0 : ℚ) < (H n : ℚ) := by exact_mod_cast hH_pos n
    have hlt_q : (H (n + 1) : ℚ) < (H n : ℚ) := by
      change (obliqueIntNorm 1 (obliquePairStep 1 p).2 : ℚ) < (H n : ℚ)
      rw [hstep]
      nlinarith
    exact_mod_cast hlt_q
  -- Contradicts strict descent of positive integers
  have hdesc : ∀ n, (H n).toNat + n ≤ (H 0).toNat := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      have h1 := hH_strict n
      have h2 := hH_pos n
      have h3 := hH_pos (n + 1)
      omega
  have := hdesc ((H 0).toNat + 1)
  omega

/-! ## Main Theorem 7: Explicit Six-Cycle in `ℤ[(-1 + √(-11))/2]` (`c = 3`) -/

/-- Explicit non-terminating 6-cycle for the oblique floor continued fraction over
`ℤ[(-1 + √(-11))/2]` (`c = 3`), starting at `(-1 - 6 τ) / 10 = ⟨-1/10, -3/5⟩`:
all 6 iterates in the cycle are distinct, `obliqueOrbit 3 z₀ (6 * k) = some z₀` for all `k`,
and `¬ ObliqueTerminates 3 z₀`. -/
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
  dsimp only
  set z0 : ObliqueElem := ⟨-1 / 10, -3 / 5⟩
  set z1 : ObliqueElem := ⟨50 / 93, -40 / 93⟩
  set z2 : ObliqueElem := ⟨-3 / 89, -53 / 89⟩
  set z3 : ObliqueElem := ⟨25 / 46, -9 / 23⟩
  set z4 : ObliqueElem := ⟨-2 / 33, -56 / 99⟩
  set z5 : ObliqueElem := ⟨50 / 103, -43 / 103⟩
  have mk_step : ∀ (a b : ℚ) (fa fb : ℤ),
      (fa : ℚ) ≤ a → a < (fa : ℚ) + 1 → (fb : ℚ) ≤ b → b < (fb : ℚ) + 1 →
      (⟨a - fa, b - fb⟩ : ObliqueElem) ≠ ⟨0, 0⟩ →
      obliqueStep 3 ⟨a, b⟩ = some (obliqueInv 3 ⟨a - fa, b - fb⟩) := by
    intro a b fa fb ha0 ha1 hb0 hb1 hne
    have hfa : ⌊a⌋ = fa := Int.floor_eq_iff.mpr ⟨ha0, ha1⟩
    have hfb : ⌊b⌋ = fb := Int.floor_eq_iff.mpr ⟨hb0, hb1⟩
    unfold obliqueStep obliqueFrac
    rw [hfa, hfb]
    simp [hne]
  have hs0 : obliqueStep 3 z0 = some z1 := by
    rw [mk_step (-1 / 10) (-3 / 5) (-1) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro h; have := congrArg ObliqueElem.s h; norm_num at this)]
    unfold obliqueInv obliqueNorm z1; congr 1; apply ObliqueElem.ext <;> norm_num
  have hs1 : obliqueStep 3 z1 = some z2 := by
    rw [mk_step (50 / 93) (-40 / 93) 0 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro h; have := congrArg ObliqueElem.s h; norm_num at this)]
    unfold obliqueInv obliqueNorm z2; congr 1; apply ObliqueElem.ext <;> norm_num
  have hs2 : obliqueStep 3 z2 = some z3 := by
    rw [mk_step (-3 / 89) (-53 / 89) (-1) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro h; have := congrArg ObliqueElem.s h; norm_num at this)]
    unfold obliqueInv obliqueNorm z3; congr 1; apply ObliqueElem.ext <;> norm_num
  have hs3 : obliqueStep 3 z3 = some z4 := by
    rw [mk_step (25 / 46) (-9 / 23) 0 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro h; have := congrArg ObliqueElem.s h; norm_num at this)]
    unfold obliqueInv obliqueNorm z4; congr 1; apply ObliqueElem.ext <;> norm_num
  have hs4 : obliqueStep 3 z4 = some z5 := by
    rw [mk_step (-2 / 33) (-56 / 99) (-1) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro h; have := congrArg ObliqueElem.s h; norm_num at this)]
    unfold obliqueInv obliqueNorm z5; congr 1; apply ObliqueElem.ext <;> norm_num
  have hs5 : obliqueStep 3 z5 = some z0 := by
    rw [mk_step (50 / 103) (-43 / 103) 0 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro h; have := congrArg ObliqueElem.s h; norm_num at this)]
    unfold obliqueInv obliqueNorm z0; congr 1; apply ObliqueElem.ext <;> norm_num
  have ho1 : obliqueOrbit 3 z0 1 = some z1 := by simp [obliqueOrbit, hs0]
  have hsucc : ∀ (m : ℕ) (u v : ObliqueElem), obliqueOrbit 3 z0 m = some u →
      obliqueStep 3 u = some v → obliqueOrbit 3 z0 (m + 1) = some v := by
    intro m u v hm hsv
    rw [obliqueOrbit.eq_2, hm]
    exact hsv
  have ho2 : obliqueOrbit 3 z0 2 = some z2 := hsucc 1 z1 z2 ho1 hs1
  have ho3 : obliqueOrbit 3 z0 3 = some z3 := hsucc 2 z2 z3 ho2 hs2
  have ho4 : obliqueOrbit 3 z0 4 = some z4 := hsucc 3 z3 z4 ho3 hs3
  have ho5 : obliqueOrbit 3 z0 5 = some z5 := hsucc 4 z4 z5 ho4 hs4
  have ho6 : obliqueOrbit 3 z0 6 = some z0 := hsucc 5 z5 z0 ho5 hs5
  have hper : ∀ k : ℕ, obliqueOrbit 3 z0 (6 * k) = some z0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ, obliqueOrbit_add 3 z0 (6 * k) 6, ih]
      exact ho6
  have hnot_term : ¬ ObliqueTerminates 3 z0 := by
    rintro ⟨n, hn⟩
    have hnone : ∀ j, obliqueOrbit 3 z0 (n + j) = none := by
      intro j
      induction j with
      | zero => exact hn
      | succ j ih =>
        rw [← Nat.add_assoc]
        simp [obliqueOrbit, ih]
    have h6 : obliqueOrbit 3 z0 (6 * (n + 1)) = some z0 := hper (n + 1)
    have heq : 6 * (n + 1) = n + (5 * n + 6) := by omega
    rw [heq, hnone (5 * n + 6)] at h6
    cases h6
  exact ⟨ho1, ho2, ho3, ho4, ho5, ho6, hper, hnot_term⟩

end FloorCFQuadraticOrders
