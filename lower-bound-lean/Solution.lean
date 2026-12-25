module
/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file ../LICENSE.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Basic.Real.Basic
import Hypercube110a

open scoped BigOperators

/-!
# Solution: Lower Bound `C_110a = S(7) ≥ 6` (Hypercube Edge-Slicing Number)

Proves both target theorems of `Challenge.lean` without importing `Challenge.lean`.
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
  intro m ⟨a, b, hcov⟩
  by_contra hlt
  have hm5 : m ≤ 5 := by omega
  have hc : CoversCube 7 m := ⟨a, b, hcov⟩
  exact not_coversCube_7_5 (hc.mono_m hm5)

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
  have hne : {m : ℕ |
      ∃ (a : Fin m → Fin 7 → ℝ) (b : Fin m → ℝ),
        ∀ (u v : Fin 7 → ℝ),
          (∀ i, u i = -1 ∨ u i = 1) →
          (∀ i, v i = -1 ∨ v i = 1) →
          (∃ j : Fin 7, u j ≠ v j ∧ ∀ i, i ≠ j → u i = v i) →
          ∃ k : Fin m,
            (∑ i : Fin 7, a k i * u i + b k) *
            (∑ i : Fin 7, a k i * v i + b k) < 0}.Nonempty := by
    refine ⟨7, fun k i => if k = i then (1 : ℝ) else 0, fun _ => 0, ?_⟩
    intro u v hu hv ⟨j, hne, _⟩
    refine ⟨j, ?_⟩
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, add_zero]
    rcases hu j with h1 | h1 <;> rcases hv j with h2 | h2 <;> simp_all
  exact le_csInf hne (fun m hm => hypercube7_slicing_ge_6 m hm)

end Hypercube110a
