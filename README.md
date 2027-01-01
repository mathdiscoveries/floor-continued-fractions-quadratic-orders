# Floor Continued Fractions over Imaginary Quadratic Orders (Lean 4)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Overview

Pure-kernel Lean 4 (`v4.35.0` + Mathlib) formalization of coordinate-floor continued fractions
`z ↦ 1 / (z - floor(z))` over rectangular imaginary quadratic orders `ℤ[√(-d)]` (`d ≥ 1`) and
oblique half-integral imaginary quadratic orders `ℤ[(-1 + √(-(4c - 1))) / 2]` (`c = 1, 2, 3`).

All `15` compared declarations (`7` main theorems, `7` supporting propositions, and `1` lemma) are proved in `Solution.lean` and the audited library modules under
`FloorCFQuadraticOrders/` with `0 sorry`, `0 native_decide`, and only the three standard Lean 4
axioms `{propext, Quot.sound, Classical.choice}`. When submitted to the Palomar Registry, Palomar Comparator will check `Solution.lean` against
`Challenge.lean`, which holds standalone theorem specifications with `sorry` placeholders by
design.

## Main Theorems (`7`) and Supporting Results (`7` Propositions, `1` Lemma) — `15/15` Compared Declarations

### Main Theorems (`7`)
1. **Universal Constant-Digit Descent (`RectDescent.lean`):**
   - `rect_eventually_constant_digit`: for every integer `d ≥ 1` and every `z ∈ ℚ(√(-d))`, the
     rectangular floor continued fraction over `ℤ[√(-d)]` either terminates in `ℤ[√(-d)]` or
     eventually produces only the constant digit `-√(-d)` (coordinate floor `(0, -1)`).
2. **Complete Classification of Infinite Rectangular Tails (`EllipticParabolicHyperbolic.lean`):**
   - `rect_elliptic_classification` (`d = 1, 2, 3`, periods `3, 4, 6`, or unique fixed point
     `(1 - √(-3)) / 2` for `d = 3`).
   - `rect_parabolic_d4_dichotomy` (`d = 4` trichotomy: termination, fixed point `-i`, or
     explicit non-repeating tail `z_{K+n} = -i + 1 / (u - n i) → -i`).
   - `rect_hyperbolic_convergence` (`d ≥ 5` non-rationality of fixed points, pairwise distinct
     tail iterates, and convergence of every infinite orbit in `ℂ` to `z* = i (√(d - 4) - √d) / 2`).
3. **Oblique Half-Integral Orders (`ObliqueDescent.lean`):**
   - `oblique_d7_universal_termination`: universal termination in `ℤ[(-1 + √(-7)) / 2]` (`c = 2`).
   - `oblique_d3_universal_termination`: universal termination in `ℤ[(-1 + √(-3)) / 2]` (`c = 1`).
   - `oblique_d11_six_cycle`: explicit non-terminating 6-cycle starting at `(-1 - 6τ) / 10 ∈ ℚ(√(-11))`
     with digits in `ℤ[(-1 + √(-11)) / 2]` (`c = 3`), showing discriminant `-7` is sharp in this oblique basis.

### Supporting Propositions (`7`) and Lemma (`1`)
- **Complex Embedding Homomorphisms (`ComplexEmbedding.lean`):**
  `rectToComplex_rectStep`, `obliqueToComplex_obliqueStep`
- **Purely Real Rational Termination (`RectDescent.lean`):**
  `rectTerminates_of_real`
- **Elliptic, Parabolic, and Hyperbolic Structural Propositions (`EllipticParabolicHyperbolic.lean`):**
  `rect_elliptic_mobius_period`, `rect_elliptic_infinitely_many_disjoint_cycles`,
  `rect_parabolic_half_strip_invariant`, `rect_parabolic_linear_denom_witness`,
  `rect_hyperbolic_strip_invariant`

## Prior Work

- **A. Hurwitz (1887)**, *Über die Entwicklung complexer Grössen in Kettenbrüche*, *Acta Math.* 11, 187–200, `doi:10.1007/BF02612324` (bibliographic record verified via Crossref; the original was not read): classical nearest-integer complex continued fractions over Gaussian integers.
- **S. G. Dani and A. Nogueira (2014)**, *Continued fractions for complex numbers and values of binary quadratic forms*, *Trans. Amer. Math. Soc.* 366(7), 3553–3583, `doi:10.1090/S0002-9947-2014-06003-0`, `arXiv:1102.3754` (read in full): systematic study of complex continued fraction algorithms and convergence properties.
- **C. Kalle, F. M. Sélley, and J. M. Thuswaldner (2025)**, *A finiteness condition for complex continued fraction algorithms*, *Proc. Amer. Math. Soc.*, `doi:10.1090/proc/17380`, `arXiv:2406.18689` (read in full): finiteness criteria for complex continued fraction maps over imaginary quadratic fields.
- **H. Nakada, R. Natsui, and M. Toyosumi (2025)**, *On continued fraction maps associated with a submodule of $\mathcal{O}(\sqrt{-3})$*, `arXiv:2503.16077` (read in full): complex continued fraction maps on Eisenstein-integer submodules.
- **C. O'Sullivan (2025)**, *Integer continued fractions for complex numbers*, `arXiv:2508.15078` (abstract read): complex integer continued fractions from the Lagrange–Gauss algorithm; related work, not used in the Lean development.
- **I. Short, M. Stanier, M. van Son, and A. Zabolotskii (2026)**, *Optimal local convergence criteria for integer and Gaussian integer continued fractions*, `arXiv:2608.13199` (abstract read): local convergence criteria; related work, not used in the Lean development.
- Daniel E. Martin, "Continued fractions over non-Euclidean imaginary quadratic rings" ([arXiv:1908.00121](https://arxiv.org/abs/1908.00121)) (read in full in the prior-work search of 2026-12-25): related work, not used in the Lean development.
- Adam Abrams, "Finite partitions for several complex continued fraction algorithms" ([arXiv:1911.01999](https://arxiv.org/abs/1911.01999)) (read in part, including sections 2.1 and 4.6): related work, not used in the Lean development.
- Anton Lukyanenko, Joseph Vandehey, "Convergence of improper Iwasawa Continued Fractions" ([arXiv:2205.12801](https://arxiv.org/abs/2205.12801)) (read in part, including Theorems 1.2 and 1.3): related work, not used in the Lean development.
- Kangrae Park, "Borel--Bernstein, Hirst-type, and Legendre-type Theorems for Complex Continued Fractions over Imaginary Quadratic Fields" ([arXiv:2604.15293](https://arxiv.org/abs/2604.15293)) (read in part, pp. 2 and 4): related work, not used in the Lean development.
- François Morain, "Division algorithms for norm-Euclidean imaginary quadratic fields" ([arXiv:2604.19213](https://arxiv.org/abs/2604.19213)) (abstract read): related work, not used in the Lean development.

## Verification

- `lake build FloorCFQuadraticOrders Challenge Solution`
- `lake env lean FloorCFQuadraticOrders/Verify.lean`
- `formalization.yaml` maps all 15 informal statements to their Lean declarations.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
