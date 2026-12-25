module
/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file ../LICENSE.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Basic.Real.Basic

open scoped BigOperators

/-!
# Challenge: Lower Bound `C_110a = S(7) ≥ 6` (Hypercube Edge-Slicing Number)

Self-contained problem statement (zero local imports, zero custom definitions)
matching `constants/110a.md` of `teorth/optimizationproblems`.
-/

namespace Hypercube110a

/-- No five (or fewer) real affine hyperplanes can strictly slice all 448 edges of
the seven-dimensional hypercube `{-1, 1}^7`. -/
public theorem hypercube7_slicing_ge_6 :
    ∀ (m : ℕ),
      (∃ (a : Fin m → Fin 7 → ℝ) (b : Fin m → ℝ),
        ∀ (u v : Fin 7 → ℝ),
          (∀ i, u i = -1 ∨ u i = 1) →
          (∀ i, v i = -1 ∨ v i = 1) →
          (∃ j : Fin 7, u j ≠ v j ∧ ∀ i, i ≠ j → u i = v i) →
          ∃ k : Fin m,
            (∑ i : Fin 7, a k i * u i + b k) *
            (∑ i : Fin 7, a k i * v i + b k) < 0) →
      6 ≤ m := by
  sorry

/-- Exact lower bound `6 ≤ S(7)` stated in terms of `sInf` of the number of real affine
hyperplanes slicing all edges of `{-1, 1}^7`. -/
public theorem hypercube7_slicing_sInf_ge_6 :
    6 ≤ sInf {m : ℕ |
      ∃ (a : Fin m → Fin 7 → ℝ) (b : Fin m → ℝ),
        ∀ (u v : Fin 7 → ℝ),
          (∀ i, u i = -1 ∨ u i = 1) →
          (∀ i, v i = -1 ∨ v i = 1) →
          (∃ j : Fin 7, u j ≠ v j ∧ ∀ i, i ≠ j → u i = v i) →
          ∃ k : Fin m,
            (∑ i : Fin 7, a k i * u i + b k) *
            (∑ i : Fin 7, a k i * v i + b k) < 0} := by
  sorry

end Hypercube110a
