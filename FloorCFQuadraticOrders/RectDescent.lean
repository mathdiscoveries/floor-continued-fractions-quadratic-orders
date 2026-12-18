/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FloorCFQuadraticOrders.ComplexEmbedding

import Mathlib.Tactic

/-!
# Rectangular Floor Continued Fraction Descent (`ℤ[√(-d)]`, `d ≥ 1`)

Generated and checked by AI systems.

Proves that for every integer `d ≥ 1` and every `z ∈ ℚ(√(-d))`, the coordinate-floor
continued fraction `z ↦ 1 / (z - floor(z))` either terminates in `ℤ[√(-d)]` or
eventually produces only the constant digit `-√(-d)` (i.e. `rectFloor w = (0, -1)`).

Proof structure:
1. Real-tail Euclidean denominator descent excludes any real iterate on an infinite orbit.
2. Uncancelled integral pair recurrence `(A_n, B_n)` in `ℤ[√(-d)]` gives integer height
   `H_n = |B_n|² > 0` with `H_n s_n, H_n t_n, H_n |z_n|² ∈ ℤ`.
3. Non-increasing nonnegative integer potential `J_n = H_n s_n` forces eventual `0 ≤ s_n < 1`.
4. Integer potential `E_n = H_n (|z_n|² + 1 + d t_n)` satisfies
   `E_{n+1} - E_n = H_n d (k_n - 1)(2 t_n + k_n)` (`k_n = -⌊t_n⌋ ≥ 1`), which vanishes for
   `k_n = 1` and drops strictly for `k_n ≥ 2`. Either `E_n ≥ 0` stabilizes with `k_n = 1`,
   or once `E_n < 0` we have `-1 < t_n < 0`, forcing `k_n = 1` and `E_{n+1} = E_n < 0` forever.
-/

@[expose] public section

namespace FloorCFQuadraticOrders

/-! ## Basic Orbit Utilities -/

lemma rectOrbit_none_add (d : ℕ) (z : RectElem) {n : ℕ} (h : rectOrbit d z n = none) :
    ∀ k : ℕ, rectOrbit d z (n + k) = none
  | 0 => h
  | k + 1 => by
    rw [← Nat.add_assoc]
    simp [rectOrbit, rectOrbit_none_add d z h k]

lemma rectOrbit_add (d : ℕ) (z : RectElem) (m : ℕ) :
    ∀ n : ℕ, rectOrbit d z (m + n) =
      match rectOrbit d z m with
      | none => none
      | some w => rectOrbit d w n
  | 0 => by
    cases h : rectOrbit d z m <;> simp [rectOrbit]
  | n + 1 => by
    rw [← Nat.add_assoc]
    simp only [rectOrbit]
    rw [rectOrbit_add d z m n]
    cases rectOrbit d z m with
    | none => rfl
    | some w => rfl

lemma rectTerminates_iff_not_infinite (d : ℕ) (z : RectElem) :
    RectTerminates d z ↔ ¬ RectInfinite d z := by
  unfold RectTerminates RectInfinite
  constructor
  · rintro ⟨n, hn⟩ hinf
    have := hinf n
    rw [hn] at this
    simp at this
  · intro hnot
    by_contra hnone
    apply hnot
    intro n
    cases h : rectOrbit d z n with
    | none => exact False.elim (hnone ⟨n, h⟩)
    | some _ => rfl

lemma rectFrac_bounds (z : RectElem) :
    0 ≤ (rectFrac z).s ∧ (rectFrac z).s < 1 ∧ 0 ≤ (rectFrac z).t ∧ (rectFrac z).t < 1 := by
  unfold rectFrac
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [Int.floor_le z.s]
  · linarith [Int.lt_floor_add_one z.s]
  · linarith [Int.floor_le z.t]
  · linarith [Int.lt_floor_add_one z.t]

lemma exists_const_tail_of_antitone_nat :
    ∀ (k : ℕ) (f : ℕ → ℕ), f 0 ≤ k → (∀ n, f (n + 1) ≤ f n) →
      ∃ N : ℕ, ∀ n ≥ N, f (n + 1) = f n
  | 0, f, h0, hanti => by
    refine ⟨0, fun n _ => ?_⟩
    have hf : ∀ m, f m = 0 := by
      intro m
      induction m with
      | zero => omega
      | succ m ih =>
        have := hanti m
        omega
    rw [hf (n + 1), hf n]
  | k + 1, f, h0, hanti => by
    by_cases hconst : ∀ n, f n = f 0
    · refine ⟨0, fun n _ => ?_⟩
      rw [hconst (n + 1), hconst n]
    · push Not at hconst
      rcases hconst with ⟨m, hm⟩
      have hle : ∀ i, f i ≤ f 0 := by
        intro i
        induction i with
        | zero => exact le_rfl
        | succ i ih => exact le_trans (hanti i) ih
      have hlt : f m < f 0 := lt_of_le_of_ne (hle m) hm
      have hmk : f m ≤ k := by omega
      rcases exists_const_tail_of_antitone_nat k (fun i => f (m + i)) hmk
        (fun i => by
          have := hanti (m + i)
          simpa [Nat.add_assoc] using this) with ⟨N, hN⟩
      refine ⟨m + N, fun n hn => ?_⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
      have hj := hN (N + j) (Nat.le_add_right N j)
      simpa [Nat.add_assoc] using hj

/-! ## Euclidean Denominator Descent on Real Points -/

lemma rat_inv_fract_den_lt (s : ℚ) (hx : s - (⌊s⌋ : ℚ) ≠ 0) :
    ((s - (⌊s⌋ : ℚ))⁻¹).den < s.den := by
  set x : ℚ := s - (⌊s⌋ : ℚ)
  have hx_pos : 0 < x := lt_of_le_of_ne (by linarith [Int.floor_le s]) (Ne.symm hx)
  have hx_lt1 : x < 1 := by linarith [Int.lt_floor_add_one s]
  set r : ℤ := s.num - ⌊s⌋ * (s.den : ℤ)
  have hq_pos : (0 : ℚ) < (s.den : ℚ) := by exact_mod_cast s.den_pos
  have hx_eq : x = (r : ℚ) / (s.den : ℚ) := by
    have hnum : (s.num : ℚ) = s * (s.den : ℚ) := by
      have hs := Rat.num_div_den s
      calc (s.num : ℚ) = ((s.num : ℚ) / (s.den : ℚ)) * (s.den : ℚ) := by
            field_simp [ne_of_gt hq_pos]
        _ = s * (s.den : ℚ) := by rw [hs]
    change s - (⌊s⌋ : ℚ) = ((s.num - ⌊s⌋ * (s.den : ℤ) : ℤ) : ℚ) / (s.den : ℚ)
    push_cast
    rw [hnum]
    field_simp [ne_of_gt hq_pos]
    try ring
  have hr_pos_q : (0 : ℚ) < (r : ℚ) := by
    have : (0 : ℚ) < (r : ℚ) / (s.den : ℚ) := hx_eq ▸ hx_pos
    exact (div_pos_iff_of_pos_right hq_pos).mp this
  have hr_lt_q : (r : ℚ) < (s.den : ℚ) := by
    have : (r : ℚ) / (s.den : ℚ) < 1 := hx_eq ▸ hx_lt1
    exact (div_lt_one hq_pos).mp this
  have hr_pos : (0 : ℤ) < r := by exact_mod_cast hr_pos_q
  have hr_lt : r < (s.den : ℤ) := by exact_mod_cast hr_lt_q
  set y : ℚ := x⁻¹
  have hinv_eq : y = (s.den : ℚ) / (r : ℚ) := by
    change x⁻¹ = (s.den : ℚ) / (r : ℚ)
    rw [hx_eq, inv_div]
  have hcross_q : (y.num : ℚ) * (r : ℚ) = (s.den : ℚ) * (y.den : ℚ) := by
    have h1 := Rat.num_div_den y
    have h2 : (y.num : ℚ) / (y.den : ℚ) = (s.den : ℚ) / (r : ℚ) := h1.trans hinv_eq
    have hd1 : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
    have hr0 : (r : ℚ) ≠ 0 := ne_of_gt hr_pos_q
    field_simp [hd1, hr0] at h2
    linarith
  have hcross_z : y.num * r = (s.den : ℤ) * (y.den : ℤ) := by
    exact_mod_cast hcross_q
  have hcross_nat : y.num.natAbs * r.natAbs = s.den * y.den := by
    have h1 := congrArg Int.natAbs hcross_z
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
    exact h1
  have hdvd : y.den ∣ y.num.natAbs * r.natAbs := by
    refine ⟨s.den, ?_⟩
    linarith
  have hdvd_r : y.den ∣ r.natAbs :=
    y.reduced.symm.dvd_of_dvd_mul_left hdvd
  have hr_nat_pos : 0 < r.natAbs := Int.natAbs_pos.mpr (ne_of_gt hr_pos)
  have hle_r : y.den ≤ r.natAbs := Nat.le_of_dvd hr_nat_pos hdvd_r
  have hr_nat_lt : r.natAbs < s.den := by omega
  exact lt_of_le_of_lt hle_r hr_nat_lt

lemma rectTerminates_of_real_aux (d : ℕ) :
    ∀ (q : ℕ) (s : ℚ), s.den ≤ q → RectTerminates d ⟨s, 0⟩
  | 0, s, hq => absurd s.den_pos (by omega)
  | q + 1, s, hq => by
    by_cases hx : s - (⌊s⌋ : ℚ) = 0
    · refine ⟨1, ?_⟩
      simp [rectOrbit, rectStep, rectFrac, hx]
    · have hlt : ((s - (⌊s⌋ : ℚ))⁻¹).den < s.den := rat_inv_fract_den_lt s hx
      have hle : ((s - (⌊s⌋ : ℚ))⁻¹).den ≤ q := by omega
      rcases rectTerminates_of_real_aux d q ((s - (⌊s⌋ : ℚ))⁻¹) hle with ⟨n, hn⟩
      refine ⟨n + 1, ?_⟩
      have hstep : rectStep d ⟨s, 0⟩ = some ⟨(s - (⌊s⌋ : ℚ))⁻¹, 0⟩ := by
        unfold rectStep rectFrac rectInv rectNorm
        simp only [Int.floor_zero, Int.cast_zero, sub_zero, RectElem.mk.injEq, and_true, hx,
          ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
          neg_zero, zero_div, Option.some.injEq]
        field_simp [hx]
      have hadd := rectOrbit_add d ⟨s, 0⟩ 1 n
      rw [Nat.add_comm]
      rw [hadd]
      simpa [rectOrbit, hstep] using hn

/-- Any purely real rational point `z = s + 0 √(-d)` terminates in finitely many steps. -/
theorem rectTerminates_of_real (d : ℕ) (s : ℚ) : RectTerminates d ⟨s, 0⟩ :=
  rectTerminates_of_real_aux d s.den s le_rfl

/-! ## Uncancelled Integral Pair Recurrence in `ℤ[√(-d)]` -/

/-- Multiplication in `ℤ[√(-d)]`. -/
def rectIntMul (d : ℕ) (u v : ℤ × ℤ) : ℤ × ℤ :=
  (u.1 * v.1 - (d : ℤ) * u.2 * v.2, u.1 * v.2 + u.2 * v.1)

/-- Integer norm `a² + d b²` on `ℤ[√(-d)]`. -/
def rectIntNorm (d : ℕ) (u : ℤ × ℤ) : ℤ :=
  u.1 ^ 2 + (d : ℤ) * u.2 ^ 2

/-- Quotient `A / B ∈ ℚ(√(-d))` for `A, B ∈ ℤ[√(-d)]`. -/
def rectIntDiv (d : ℕ) (A B : ℤ × ℤ) : RectElem :=
  ⟨((A.1 * B.1 + (d : ℤ) * A.2 * B.2 : ℤ) : ℚ) / (rectIntNorm d B : ℚ),
   ((A.2 * B.1 - A.1 * B.2 : ℤ) : ℚ) / (rectIntNorm d B : ℚ)⟩

/-- Initial integral representation `(A₀, B₀)` of `z₀ ∈ ℚ(√(-d))` with `B₀ = (q, 0)`. -/
def rectInitPair (z : RectElem) : (ℤ × ℤ) × (ℤ × ℤ) :=
  ((z.s.num * (z.t.den : ℤ), z.t.num * (z.s.den : ℤ)), ((z.s.den : ℤ) * (z.t.den : ℤ), 0))

/-- One uncancelled step `(A, B) ↦ (B, A - g B)` where `g = floor(A / B)`. -/
def rectPairStep (d : ℕ) (p : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) :=
  let A := p.1
  let B := p.2
  let g := rectFloor (rectIntDiv d A B)
  let gB := rectIntMul d g B
  (B, (A.1 - gB.1, A.2 - gB.2))

/-- The `n`-th integral pair `(A_n, B_n)` along the expansion of `z₀`. -/
def rectPairSeq (d : ℕ) (z : RectElem) : ℕ → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => rectInitPair z
  | n + 1 => rectPairStep d (rectPairSeq d z n)

lemma rectIntNorm_init_pos (d : ℕ) (z : RectElem) :
    0 < rectIntNorm d (rectInitPair z).2 := by
  unfold rectIntNorm rectInitPair
  have h1 : (0 : ℤ) < (z.s.den : ℤ) := by exact_mod_cast z.s.den_pos
  have h2 : (0 : ℤ) < (z.t.den : ℤ) := by exact_mod_cast z.t.den_pos
  have hprod : (0 : ℤ) < (z.s.den : ℤ) * (z.t.den : ℤ) := mul_pos h1 h2
  nlinarith

lemma rectIntDiv_init (d : ℕ) (z : RectElem) :
    rectIntDiv d (rectInitPair z).1 (rectInitPair z).2 = z := by
  cases z with
  | mk s t =>
    unfold rectIntDiv rectIntNorm rectInitPair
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
    simp only [RectElem.mk.injEq]
    constructor
    · push_cast
      rw [hs, ht]
      field_simp [h1, h2]
      try ring
    · push_cast
      rw [hs, ht]
      field_simp [h1, h2]
      try ring

lemma rectIntDiv_norm_identity (d : ℕ) (A B : ℤ × ℤ) (hB : rectIntNorm d B ≠ 0) :
    (rectIntNorm d B : ℚ) * rectNorm d (rectIntDiv d A B) = (rectIntNorm d A : ℚ) := by
  have hBq : (rectIntNorm d B : ℚ) ≠ 0 := by exact_mod_cast hB
  unfold rectNorm rectIntDiv rectIntNorm at *
  push_cast at *
  field_simp [hBq]
  try ring

lemma rectPairStep_props {d : ℕ} (hd : 1 ≤ d) {A B : ℤ × ℤ} (hB : 0 < rectIntNorm d B)
    (hw : rectFrac (rectIntDiv d A B) ≠ ⟨0, 0⟩) :
    let p' := rectPairStep d (A, B)
    0 < rectIntNorm d p'.2 ∧
    (rectIntNorm d p'.2 : ℚ) = (rectIntNorm d B : ℚ) * rectNorm d (rectFrac (rectIntDiv d A B)) ∧
    rectIntDiv d p'.1 p'.2 = rectInv d (rectFrac (rectIntDiv d A B)) := by
  dsimp only [rectPairStep]
  set z := rectIntDiv d A B
  set g := rectFloor z
  set B' : ℤ × ℤ := (A.1 - (rectIntMul d g B).1, A.2 - (rectIntMul d g B).2)
  have hBq : (0 : ℚ) < (rectIntNorm d B : ℚ) := by exact_mod_cast hB
  have hBne : (rectIntNorm d B : ℚ) ≠ 0 := ne_of_gt hBq
  have hdiv_B' : rectIntDiv d B' B = rectFrac z := by
    have hB'1 : B'.1 = A.1 - (g.1 * B.1 - (d : ℤ) * g.2 * B.2) := rfl
    have hB'2 : B'.2 = A.2 - (g.1 * B.2 + g.2 * B.1) := rfl
    have hg1 : g.1 = ⌊z.s⌋ := rfl
    have hg2 : g.2 = ⌊z.t⌋ := rfl
    refine RectElem.ext ?_ ?_
    · change ((B'.1 * B.1 + (d : ℤ) * B'.2 * B.2 : ℤ) : ℚ) / (rectIntNorm d B : ℚ) =
          ((A.1 * B.1 + (d : ℤ) * A.2 * B.2 : ℤ) : ℚ) / (rectIntNorm d B : ℚ) - (⌊z.s⌋ : ℚ)
      rw [hB'1, hB'2, ← hg1]
      unfold rectIntNorm at hBne ⊢
      push_cast at hBne ⊢
      field_simp [hBne]
      try ring
    · change ((B'.2 * B.1 - B'.1 * B.2 : ℤ) : ℚ) / (rectIntNorm d B : ℚ) =
          ((A.2 * B.1 - A.1 * B.2 : ℤ) : ℚ) / (rectIntNorm d B : ℚ) - (⌊z.t⌋ : ℚ)
      have hX : ((B'.2 * B.1 - B'.1 * B.2 : ℤ) : ℚ) =
          ((A.2 * B.1 - A.1 * B.2 : ℤ) : ℚ) - (⌊z.t⌋ : ℚ) * (rectIntNorm d B : ℚ) := by
        rw [hB'1, hB'2, ← hg2]
        unfold rectIntNorm
        push_cast
        ring
      rw [hX, sub_div, mul_div_assoc, div_self hBne, mul_one]
  have hnorm_B' : (rectIntNorm d B' : ℚ) = (rectIntNorm d B : ℚ) * rectNorm d (rectFrac z) := by
    have hid := rectIntDiv_norm_identity d B' B (ne_of_gt hB)
    rw [hdiv_B'] at hid
    exact hid.symm
  have hNw_pos : 0 < rectNorm d (rectFrac z) := rectNorm_pos hd hw
  have hB'_pos_q : (0 : ℚ) < (rectIntNorm d B' : ℚ) := by
    rw [hnorm_B']
    exact mul_pos hBq hNw_pos
  have hB'_pos : 0 < rectIntNorm d B' := by exact_mod_cast hB'_pos_q
  have hB'_ne : (rectIntNorm d B' : ℚ) ≠ 0 := ne_of_gt hB'_pos_q
  have hNw_ne : rectNorm d (rectFrac z) ≠ 0 := ne_of_gt hNw_pos
  have hinv_eq : rectIntDiv d B B' = rectInv d (rectFrac z) := by
    have hws : (rectFrac z).s = ((B'.1 * B.1 + (d : ℤ) * B'.2 * B.2 : ℤ) : ℚ) / (rectIntNorm d B : ℚ) := by
      have := congrArg RectElem.s hdiv_B'
      simpa [rectIntDiv] using this.symm
    have hwt : (rectFrac z).t = ((B'.2 * B.1 - B'.1 * B.2 : ℤ) : ℚ) / (rectIntNorm d B : ℚ) := by
      have := congrArg RectElem.t hdiv_B'
      simpa [rectIntDiv] using this.symm
    unfold rectIntDiv rectInv
    rw [hws, hwt, hnorm_B']
    refine RectElem.ext ?_ ?_
    · push_cast
      field_simp [hBne, hNw_ne]
      try ring
    · push_cast
      field_simp [hBne, hNw_ne]
      try ring
  exact ⟨hB'_pos, hnorm_B', hinv_eq⟩

/-! ## Main Theorem 1: Eventual Constant Digit `-√(-d)` -/

lemma rectPairSeq_infinite_inv {d : ℕ} (hd : 1 ≤ d) {z₀ : RectElem}
    (hinf : RectInfinite d z₀) :
    ∀ n : ℕ,
      let p := rectPairSeq d z₀ n
      0 < rectIntNorm d p.2 ∧
      rectOrbit d z₀ n = some (rectIntDiv d p.1 p.2) := by
  intro n
  induction n with
  | zero =>
    simp only [rectPairSeq, rectOrbit]
    exact ⟨rectIntNorm_init_pos d z₀, congrArg some (rectIntDiv_init d z₀).symm⟩
  | succ n ih =>
    rcases ih with ⟨hBn, horb⟩
    set p := rectPairSeq d z₀ n
    set z := rectIntDiv d p.1 p.2
    have hnext_some : (rectOrbit d z₀ (n + 1)).isSome := hinf (n + 1)
    have hstep_some : (rectStep d z).isSome := by
      simpa [rectOrbit, horb] using hnext_some
    have hw : rectFrac z ≠ ⟨0, 0⟩ := by
      intro h0
      simp [rectStep, h0] at hstep_some
    have hprops := rectPairStep_props hd hBn hw
    rcases hprops with ⟨hB', _, hdiv'⟩
    refine ⟨hB', ?_⟩
    simp only [rectOrbit, horb, rectStep, hw, ↓reduceIte, rectPairSeq]
    exact congrArg some hdiv'.symm

/-- For every integer `d ≥ 1` and every `z ∈ ℚ(√(-d))`, the rectangular floor continued fraction
over `ℤ[√(-d)]` either terminates in finitely many steps or eventually produces only the constant
digit `-√(-d)` (i.e., coordinate floor `(0, -1)`). -/
theorem rect_eventually_constant_digit (d : ℕ) (hd : 1 ≤ d) (z₀ : RectElem) :
    RectTerminates d z₀ ∨
      ∃ N : ℕ, ∀ n ≥ N, ∃ w : RectElem, rectOrbit d z₀ n = some w ∧ rectFloor w = (0, -1) := by
  by_cases hterm : RectTerminates d z₀
  · exact Or.inl hterm
  · right
    have hinf : RectInfinite d z₀ := by
      rw [rectTerminates_iff_not_infinite] at hterm
      exact not_not.mp hterm
    have hinv := rectPairSeq_infinite_inv hd hinf
    let A : ℕ → ℤ × ℤ := fun n => (rectPairSeq d z₀ n).1
    let B : ℕ → ℤ × ℤ := fun n => (rectPairSeq d z₀ n).2
    let H : ℕ → ℤ := fun n => rectIntNorm d (B n)
    let z : ℕ → RectElem := fun n => rectIntDiv d (A n) (B n)
    let w : ℕ → RectElem := fun n => rectFrac (z n)
    have hH_pos : ∀ n, 0 < H n := fun n => (hinv n).1
    have horb : ∀ n, rectOrbit d z₀ n = some (z n) := fun n => (hinv n).2
    have hw_ne : ∀ n, w n ≠ ⟨0, 0⟩ := by
      intro n h0
      have h1 := hinf (n + 1)
      have h2 : rectOrbit d z₀ (n + 1) = none := by
        simp [rectOrbit, horb n, rectStep, w, h0]
      rw [h2] at h1
      simp at h1
    have hstep_eq : ∀ n, z (n + 1) = rectInv d (w n) := by
      intro n
      have h1 : rectOrbit d z₀ (n + 1) = some (z (n + 1)) := horb (n + 1)
      have h2 : rectOrbit d z₀ (n + 1) = some (rectInv d (w n)) := by
        simp [rectOrbit, horb n, rectStep, w, hw_ne n]
      exact Option.some.inj (h1.symm.trans h2)
    have hH_step : ∀ n, (H (n + 1) : ℚ) = (H n : ℚ) * rectNorm d (w n) := by
      intro n
      exact (rectPairStep_props hd (hH_pos n) (hw_ne n)).2.1
    have hz_st_sign : ∀ n, 0 ≤ (z (n + 1)).s ∧ (z (n + 1)).t < 0 := by
      intro n
      have hwb := rectFrac_bounds (z n)
      have hNw : 0 < rectNorm d (w n) := rectNorm_pos hd (hw_ne n)
      have hs_nonneg : 0 ≤ (z (n + 1)).s := by
        rw [hstep_eq n]
        exact div_nonneg hwb.1 (le_of_lt hNw)
      have ht_nonpos : (z (n + 1)).t ≤ 0 := by
        rw [hstep_eq n]
        unfold rectInv
        have : 0 ≤ (w n).t / rectNorm d (w n) := div_nonneg hwb.2.2.1 (le_of_lt hNw)
        linarith [neg_div (rectNorm d (w n)) (w n).t]
      have ht_ne : (z (n + 1)).t ≠ 0 := by
        intro ht0
        have hreal : z (n + 1) = ⟨(z (n + 1)).s, 0⟩ := by
          cases hz : z (n + 1)
          simp_all
        rcases rectTerminates_of_real d (z (n + 1)).s with ⟨m, hm⟩
        have hnone : rectOrbit d z₀ ((n + 1) + m) = none := by
          rw [rectOrbit_add d z₀ (n + 1) m, horb (n + 1), hreal]
          exact hm
        exact hterm ⟨(n + 1) + m, hnone⟩
      exact ⟨hs_nonneg, lt_of_le_of_ne ht_nonpos ht_ne⟩
    -- Step 2: Non-increasing integer potential J_n = H_n * s_n
    let J : ℕ → ℤ := fun n => (A n).1 * (B n).1 + (d : ℤ) * (A n).2 * (B n).2
    have hJ_val : ∀ n, (J n : ℚ) = (H n : ℚ) * (z n).s := by
      intro n
      have hHne : (H n : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (hH_pos n)
      change (J n : ℚ) = (H n : ℚ) * ((J n : ℚ) / (H n : ℚ))
      field_simp [hHne]
    have hJ_nonneg : ∀ n, 0 ≤ J (n + 1) := by
      intro n
      have hq : (0 : ℚ) ≤ (J (n + 1) : ℚ) := by
        rw [hJ_val (n + 1)]
        exact mul_nonneg (by exact_mod_cast le_of_lt (hH_pos (n + 1))) (hz_st_sign n).1
      exact_mod_cast hq
    have hJ_step : ∀ n, J (n + 1) = J n - H n * ⌊(z n).s⌋ := by
      intro n
      have hNw : rectNorm d (w n) ≠ 0 := ne_of_gt (rectNorm_pos hd (hw_ne n))
      have hq : (J (n + 1) : ℚ) = (J n : ℚ) - (H n : ℚ) * (⌊(z n).s⌋ : ℚ) := by
        rw [hJ_val (n + 1), hH_step n, hstep_eq n]
        simp only [rectInv]
        have hmul : (H n : ℚ) * rectNorm d (w n) * ((w n).s / rectNorm d (w n)) =
            (H n : ℚ) * (w n).s := by field_simp [hNw]
        rw [hmul]
        change (H n : ℚ) * ((z n).s - (⌊(z n).s⌋ : ℚ)) = (J n : ℚ) - (H n : ℚ) * (⌊(z n).s⌋ : ℚ)
        rw [hJ_val n]
        ring
      exact_mod_cast hq
    have hJ_anti : ∀ k, (J (k + 2)).toNat ≤ (J (k + 1)).toNat := by
      intro k
      have hfloor_nonneg : 0 ≤ ⌊(z (k + 1)).s⌋ := Int.floor_nonneg.mpr (hz_st_sign k).1
      have hstep := hJ_step (k + 1)
      have hH1 := hH_pos (k + 1)
      have hle : J (k + 2) ≤ J (k + 1) := by nlinarith
      have hnn1 := hJ_nonneg k
      have hnn2 := hJ_nonneg (k + 1)
      omega
    rcases exists_const_tail_of_antitone_nat ((J 1).toNat) (fun k => (J (k + 1)).toNat)
      le_rfl hJ_anti with ⟨M, hM⟩
    set N₁ : ℕ := M + 1
    have hfloor_s_zero : ∀ n ≥ N₁, ⌊(z n).s⌋ = 0 := by
      intro n hn
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
      have heq_nat := hM (M + j) (Nat.le_add_right M j)
      have hnn1 := hJ_nonneg (M + j)
      have hnn2 := hJ_nonneg (M + j + 1)
      have hJeq : J (M + j + 1 + 1) = J (M + j + 1) := by
        have : (J (M + j + 1 + 1)).toNat = (J (M + j + 1)).toNat := by
          simpa [Nat.add_assoc] using heq_nat
        omega
      have hst := hJ_step (M + j + 1)
      have hHn := hH_pos (M + j + 1)
      have hprod0 : H (M + j + 1) * ⌊(z (M + j + 1)).s⌋ = 0 := by linarith
      have hfl0 : ⌊(z (M + j + 1)).s⌋ = 0 := (mul_eq_zero.mp hprod0).resolve_left (ne_of_gt hHn)
      have hidx : N₁ + j = M + j + 1 := by simp only [N₁]; omega
      rw [hidx]
      exact hfl0
    -- Step 3: Integer potential E_n = H_n (|z_n|^2 + 1 + d t_n) on n ≥ N₁
    let K : ℕ → ℤ := fun n => (A n).2 * (B n).1 - (A n).1 * (B n).2
    have hK_val : ∀ n, (K n : ℚ) = (H n : ℚ) * (z n).t := by
      intro n
      have hHne : (H n : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (hH_pos n)
      change (K n : ℚ) = (H n : ℚ) * ((K n : ℚ) / (H n : ℚ))
      field_simp [hHne]
    let E : ℕ → ℤ := fun n => rectIntNorm d (A n) + H n + (d : ℤ) * K n
    have hE_val : ∀ n, (E n : ℚ) = (H n : ℚ) * (rectNorm d (z n) + 1 + (d : ℚ) * (z n).t) := by
      intro n
      have hAn := rectIntDiv_norm_identity d (A n) (B n) (ne_of_gt (hH_pos n))
      have hKn := hK_val n
      unfold E
      push_cast
      rw [← hAn, hKn]
      ring
    have hE_diff : ∀ n ≥ N₁,
        ((E (n + 1) - E n : ℤ) : ℚ) =
          (H n : ℚ) * (d : ℚ) * (((-⌊(z n).t⌋ : ℤ) : ℚ) - 1) *
            (2 * (z n).t + ((-⌊(z n).t⌋ : ℤ) : ℚ)) := by
      intro n hn
      have hfls : ⌊(z n).s⌋ = 0 := hfloor_s_zero n hn
      have hNw : rectNorm d (w n) ≠ 0 := ne_of_gt (rectNorm_pos hd (hw_ne n))
      have hws : (w n).s = (z n).s := by
        change (z n).s - (⌊(z n).s⌋ : ℚ) = (z n).s
        rw [hfls]
        simp
      set k : ℚ := ((-⌊(z n).t⌋ : ℤ) : ℚ)
      have hwt : (w n).t = (z n).t + k := by
        change (z n).t - (⌊(z n).t⌋ : ℚ) = (z n).t + ((-⌊(z n).t⌋ : ℤ) : ℚ)
        push_cast
        ring
      have hNw_exp : rectNorm d (w n) = (z n).s ^ 2 + (d : ℚ) * ((z n).t + k) ^ 2 := by
        unfold rectNorm
        rw [hws, hwt]
      have hEn1 : (E (n + 1) : ℚ) =
          (H n : ℚ) * (1 + rectNorm d (w n) - (d : ℚ) * ((z n).t + k)) := by
        rw [hE_val (n + 1), hH_step n, hstep_eq n, rectNorm_rectInv hd (hw_ne n)]
        simp only [rectInv]
        rw [hwt]
        field_simp [hNw]
        try ring
      push_cast
      rw [hEn1, hE_val n, hNw_exp]
      unfold rectNorm
      ring
    have hk_ge_one : ∀ n ≥ N₁, (1 : ℤ) ≤ -⌊(z n).t⌋ := by
      intro n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have ht_neg : (z (m + 1)).t < 0 := (hz_st_sign m).2
      have : ⌊(z (m + 1)).t⌋ < 0 := Int.floor_lt.mpr (by simpa using ht_neg)
      omega
    have hE_step_le : ∀ n ≥ N₁, E (n + 1) ≤ E n := by
      intro n hn
      set kz : ℤ := -⌊(z n).t⌋
      have hkz1 : 1 ≤ kz := hk_ge_one n hn
      have hdq : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
      have hHq : (0 : ℚ) < (H n : ℚ) := by exact_mod_cast hH_pos n
      have hdiff := hE_diff n hn
      by_cases hk1 : kz = 1
      · have hzero : ((E (n + 1) - E n : ℤ) : ℚ) = 0 := by
          rw [hdiff]
          have : (((-⌊(z n).t⌋ : ℤ) : ℚ)) = 1 := by exact_mod_cast hk1
          rw [this]
          ring
        have hze : E (n + 1) - E n = 0 := by exact_mod_cast hzero
        omega
      · have hkz2 : 2 ≤ kz := by omega
        have hkz_q : (2 : ℚ) ≤ (kz : ℚ) := by exact_mod_cast hkz2
        have ht_lt : (z n).t < (⌊(z n).t⌋ : ℚ) + 1 := Int.lt_floor_add_one (z n).t
        have h2tk : 2 * (z n).t + (kz : ℚ) < 0 := by
          have : (⌊(z n).t⌋ : ℚ) = -(kz : ℚ) := by
            simp only [kz]
            push_cast
            ring
          linarith
        have hneg : ((E (n + 1) - E n : ℤ) : ℚ) < 0 := by
          rw [hdiff]
          have h1 : (0 : ℚ) < (H n : ℚ) * (d : ℚ) * ((kz : ℚ) - 1) :=
            mul_pos (mul_pos hHq (by linarith)) (by linarith)
          have h2 : 2 * (z n).t + (kz : ℚ) < 0 := h2tk
          change (H n : ℚ) * (d : ℚ) * ((kz : ℚ) - 1) * (2 * (z n).t + (kz : ℚ)) < 0
          nlinarith
        have hltz : E (n + 1) - E n < 0 := by exact_mod_cast hneg
        omega
    have hk_eq_one_of_E_eq : ∀ n ≥ N₁, E (n + 1) = E n → ⌊(z n).t⌋ = -1 := by
      intro n hn heq
      set kz : ℤ := -⌊(z n).t⌋
      have hkz1 : 1 ≤ kz := hk_ge_one n hn
      by_contra hne
      have hkz2 : 2 ≤ kz := by omega
      have hkz_q : (2 : ℚ) ≤ (kz : ℚ) := by exact_mod_cast hkz2
      have hdq : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
      have hHq : (0 : ℚ) < (H n : ℚ) := by exact_mod_cast hH_pos n
      have ht_lt : (z n).t < (⌊(z n).t⌋ : ℚ) + 1 := Int.lt_floor_add_one (z n).t
      have h2tk : 2 * (z n).t + (kz : ℚ) < 0 := by
        have : (⌊(z n).t⌋ : ℚ) = -(kz : ℚ) := by
          simp only [kz]
          push_cast
          ring
        linarith
      have hdiff := hE_diff n hn
      have hzero : ((E (n + 1) - E n : ℤ) : ℚ) = 0 := by
        rw [heq, sub_self, Int.cast_zero]
      rw [hdiff] at hzero
      have h1 : (0 : ℚ) < (H n : ℚ) * (d : ℚ) * ((kz : ℚ) - 1) :=
        mul_pos (mul_pos hHq (by linarith)) (by linarith)
      change (H n : ℚ) * (d : ℚ) * ((kz : ℚ) - 1) * (2 * (z n).t + (kz : ℚ)) = 0 at hzero
      nlinarith
    -- Step 4: Dichotomy on whether E_n ever becomes negative on n ≥ N₁
    by_cases hneg_exists : ∃ N ≥ N₁, E N < 0
    · rcases hneg_exists with ⟨N, hNN₁, hEN⟩
      have hstay : ∀ j : ℕ, E (N + j) < 0 ∧ ⌊(z (N + j)).t⌋ = -1 := by
        intro j
        induction j with
        | zero =>
          have hE_q : (H N : ℚ) * (rectNorm d (z N) + 1 + (d : ℚ) * (z N).t) < 0 := by
            rw [← hE_val N]
            exact_mod_cast hEN
          have hHq : (0 : ℚ) < (H N : ℚ) := by exact_mod_cast hH_pos N
          have hinner : (z N).s ^ 2 + (d : ℚ) * (z N).t ^ 2 + 1 + (d : ℚ) * (z N).t < 0 := by
            unfold rectNorm at hE_q
            nlinarith
          have hdq : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
          have hsq : 0 ≤ (z N).s ^ 2 := sq_nonneg _
          have htprod : (z N).t * ((z N).t + 1) < 0 := by nlinarith
          have ht_gt : -1 < (z N).t := by nlinarith
          have ht_lt : (z N).t < 0 := by
            obtain ⟨m, hm⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
            rw [hm]
            exact (hz_st_sign m).2
          have hflt : ⌊(z N).t⌋ = -1 := by
            rw [Int.floor_eq_iff]
            constructor <;> norm_num <;> linarith
          exact ⟨by simpa using hEN, by simpa using hflt⟩
        | succ j ih =>
          rcases ih with ⟨hEj, hflj⟩
          have hdiff := hE_diff (N + j) (by omega)
          have hEq : E (N + j + 1) = E (N + j) := by
            have h0 : ((E (N + j + 1) - E (N + j) : ℤ) : ℚ) = 0 := by
              rw [hdiff, hflj]
              norm_num
            have h0z : E (N + j + 1) - E (N + j) = 0 := by exact_mod_cast h0
            omega
          have hEnext : E (N + (j + 1)) < 0 := by
            have : N + (j + 1) = N + j + 1 := by omega
            rw [this, hEq]
            exact hEj
          have hE_q : (H (N + (j + 1)) : ℚ) *
              (rectNorm d (z (N + (j + 1))) + 1 + (d : ℚ) * (z (N + (j + 1))).t) < 0 := by
            rw [← hE_val (N + (j + 1))]
            exact_mod_cast hEnext
          have hHq : (0 : ℚ) < (H (N + (j + 1)) : ℚ) := by exact_mod_cast hH_pos (N + (j + 1))
          have hinner : (z (N + (j + 1))).s ^ 2 + (d : ℚ) * (z (N + (j + 1))).t ^ 2 + 1 +
              (d : ℚ) * (z (N + (j + 1))).t < 0 := by
            unfold rectNorm at hE_q
            nlinarith
          have hdq : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
          have hsq : 0 ≤ (z (N + (j + 1))).s ^ 2 := sq_nonneg _
          have htprod : (z (N + (j + 1))).t * ((z (N + (j + 1))).t + 1) < 0 := by nlinarith
          have ht_gt : -1 < (z (N + (j + 1))).t := by nlinarith
          have ht_lt : (z (N + (j + 1))).t < 0 := by
            have : N + (j + 1) = (N + j) + 1 := by omega
            rw [this]
            exact (hz_st_sign (N + j)).2
          have hflt : ⌊(z (N + (j + 1))).t⌋ = -1 := by
            rw [Int.floor_eq_iff]
            constructor <;> norm_num <;> linarith
          exact ⟨hEnext, hflt⟩
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
      refine ⟨z (N + j), horb (N + j), ?_⟩
      unfold rectFloor
      exact Prod.ext (hfloor_s_zero (N + j) (by omega)) (hstay j).2
    · push Not at hneg_exists
      have hE_anti_nat : ∀ k, (E (N₁ + k + 1)).toNat ≤ (E (N₁ + k)).toNat := by
        intro k
        have hle := hE_step_le (N₁ + k) (by omega)
        have hnn1 := hneg_exists (N₁ + k) (by omega)
        have hnn2 := hneg_exists (N₁ + k + 1) (by omega)
        omega
      rcases exists_const_tail_of_antitone_nat ((E N₁).toNat) (fun k => (E (N₁ + k)).toNat)
        le_rfl (fun k => by simpa [Nat.add_assoc] using hE_anti_nat k) with ⟨L, hL⟩
      refine ⟨N₁ + L, fun n hn => ?_⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
      have heq_nat := hL (L + j) (Nat.le_add_right L j)
      have hnn1 := hneg_exists (N₁ + (L + j)) (by omega)
      have hnn2 := hneg_exists (N₁ + (L + j) + 1) (by omega)
      have hEeq : E (N₁ + (L + j) + 1) = E (N₁ + (L + j)) := by
        have : (E (N₁ + (L + j) + 1)).toNat = (E (N₁ + (L + j))).toNat := by
          simpa [Nat.add_assoc] using heq_nat
        omega
      have hflt := hk_eq_one_of_E_eq (N₁ + (L + j)) (by omega) hEeq
      refine ⟨z (N₁ + L + j), horb (N₁ + L + j), ?_⟩
      unfold rectFloor
      refine Prod.ext (hfloor_s_zero (N₁ + L + j) (by omega)) ?_
      simpa [Nat.add_assoc] using hflt

end FloorCFQuadraticOrders
