# `FloorCFQuadraticOrders` Module Index

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

- `Defs.lean`: Coordinate-floor continued fraction definitions for rectangular orders `ℤ[√(-d)]`
  and oblique half-integral orders `ℤ[(-1 + √(-(4c - 1))) / 2]`, plus complex embeddings.
- `ComplexEmbedding.lean`: Homomorphism proofs identifying exact rational steps with
  `z ↦ 1 / (z - floor(z))` in `ℂ`.
- `RectDescent.lean`: Euclidean real-tail termination, integral pair recurrence `(A_n, B_n)`,
  `J = H s` descent, and `E = H(|z|² + 1 + d t)` eventual constant-digit theorem (`d ≥ 1`).
- `EllipticParabolicHyperbolic.lean`: Exact classification for `d = 1, 2, 3` (elliptic periods
  `3, 4, 6` and infinite disjoint cycle families), `d = 4` (parabolic trichotomy, invariant
  half-strip, explicit tail, and linear-denominator witness), and `d ≥ 5` (hyperbolic invariant
  strip, non-rationality of fixed points, and convergence of every infinite orbit to
  `z* = i (√(d - 4) - √d) / 2`).
- `ObliqueDescent.lean`: Piecewise integer potential universal termination for discriminant `-7`,
  strict norm-descent universal termination for discriminant `-3`, and explicit 6-cycle sharpness
  witness for discriminant `-11`.
- `Sanity.lean`: Positive/negative calibration tests for all definitions and canonical
  `*_nonvacuous` witnesses for all 13 binder-bearing compared theorems.
- `Verify.lean`: `#print axioms` verification for every compared theorem and sanity theorem.
