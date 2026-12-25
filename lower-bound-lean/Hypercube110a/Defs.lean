module
/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file ../LICENSE.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

open scoped BigOperators

/-!
# Core Definitions & Real-to-Bitmask Soundness for Hypercube Edge Slicing

Represents a real affine hyperplane `L(x) = ∑ i, a i * x i + b` on `{-1, 1}^n` in
its positive-coefficient orientation `o ∈ Nat` (`o.testBit i ↔ a i < 0`), writing
`L_or(y) = c + 2 * ∑ i, (if y.testBit i then |a i| else 0)`.
-/

@[expose] public section

namespace Hypercube110a

/-- A real `m`-plane cover of all edges of `{-1, 1}^n`. -/
def CoversCube (n m : ℕ) : Prop :=
  ∃ (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ),
    ∀ (u v : Fin n → ℝ),
      (∀ i, u i = -1 ∨ u i = 1) →
      (∀ i, v i = -1 ∨ v i = 1) →
      (∃ j : Fin n, u j ≠ v j ∧ ∀ i, i ≠ j → u i = v i) →
      ∃ k : Fin m,
        (∑ i : Fin n, a k i * u i + b k) *
        (∑ i : Fin n, a k i * v i + b k) < 0

/-- Bitwise sign evaluation of bit `i` of `mask` in `{-1, 1}`. -/
def bitSign (mask : ℕ) (i : ℕ) : ℝ :=
  if mask.testBit i then 1 else -1

/-- Positive-weight oriented affine functional on subset bitmask `y`. -/
def evalPos (n : ℕ) (w : Fin n → ℝ) (c : ℝ) (y : ℕ) : ℝ :=
  c + 2 * ∑ i : Fin n, if y.testBit i.val then w i else 0

/-- Number of set bits among `0, ..., n-1`. -/
def popcnt (n v : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun i => v.testBit i.val).card

/-- Bitwise monotonicity: subset `A ⊆ B` (i.e. `A &&& B = A`) implies `evalPos A ≤ evalPos B`. -/
theorem evalPos_mono {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (c : ℝ)
    {A B : ℕ} (hsub : A &&& B = A) :
    evalPos n w c A ≤ evalPos n w c B := by
  unfold evalPos
  have hbit : ∀ i : Fin n, A.testBit i.val = true → B.testBit i.val = true := by
    intro i hA
    have h := congrArg (fun t => t.testBit i.val) hsub
    simp only [Nat.testBit_and, hA, Bool.true_and] at h
    exact h
  have hsum : (∑ i : Fin n, if A.testBit i.val then w i else 0) ≤
      ∑ i : Fin n, if B.testBit i.val then w i else 0 := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hA : A.testBit i.val = true
    · simp only [hA, hbit i hA, ↓reduceIte, le_rfl]
    · simp only [hA, Bool.false_eq_true, ↓reduceIte]
      by_cases hB : B.testBit i.val = true
      · simp only [hB, ↓reduceIte]; exact hw i
      · simp only [hB, Bool.false_eq_true, ↓reduceIte, le_rfl]
  linarith

/-- Parallel-square weight comparison: if `A` omits `i, j` and `evalPos (A | 2^i) < 0 < evalPos (A | 2^j)`,
then `w i < w j`. -/
theorem evalPos_weight_lt {n : ℕ} {w : Fin n → ℝ} (c : ℝ)
    {i j : Fin n} (hij : i ≠ j) {A : ℕ}
    (hAi : A.testBit i.val = false) (hAj : A.testBit j.val = false)
    (hneg : evalPos n w c (A ||| (1 <<< i.val)) < 0)
    (hpos : 0 < evalPos n w c (A ||| (1 <<< j.val))) :
    w i < w j := by
  have hdiff : ∀ (r s : Fin n), r ≠ s → A.testBit r.val = false → A.testBit s.val = false →
      evalPos n w c (A ||| (1 <<< r.val)) =
        evalPos n w c A + 2 * w r := by
    intro r s _ hAr _
    unfold evalPos
    have hsum : (∑ t : Fin n, if (A ||| (1 <<< r.val)).testBit t.val then w t else 0) =
        (∑ t : Fin n, if A.testBit t.val then w t else 0) + w r := by
      have hterm : ∀ t : Fin n,
          (if (A ||| (1 <<< r.val)).testBit t.val then w t else 0) =
          (if A.testBit t.val then w t else 0) + (if t = r then w r else 0) := by
        intro t
        have htb : (A ||| (1 <<< r.val)).testBit t.val = (A.testBit t.val || (t == r)) := by
          rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
          congr 1
          by_cases h : t = r
          · subst h; simp
          · have hne : r.val ≠ t.val := fun he => h (Fin.ext he.symm)
            simp [hne, h]
        rw [htb]
        by_cases htr : t = r
        · subst htr; simp [hAr]
        · simp [htr]
      simp_rw [hterm, Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq']
      simp
    linarith
  have hi := hdiff i j hij hAi hAj
  have hj := hdiff j i hij.symm hAj hAi
  linarith

/-- Transfer of sign via `w i < w j` to any base `B` omitting `i, j`. -/
theorem evalPos_diff_eq {n : ℕ} {w : Fin n → ℝ} (c : ℝ)
    {i j : Fin n} {B : ℕ}
    (hBi : B.testBit i.val = false) (hBj : B.testBit j.val = false) :
    evalPos n w c (B ||| (1 <<< j.val)) - evalPos n w c (B ||| (1 <<< i.val)) =
      2 * (w j - w i) := by
  have hdiff : ∀ (r : Fin n), B.testBit r.val = false →
      evalPos n w c (B ||| (1 <<< r.val)) = evalPos n w c B + 2 * w r := by
    intro r hBr
    unfold evalPos
    have hsum : (∑ t : Fin n, if (B ||| (1 <<< r.val)).testBit t.val then w t else 0) =
        (∑ t : Fin n, if B.testBit t.val then w t else 0) + w r := by
      have hterm : ∀ t : Fin n,
          (if (B ||| (1 <<< r.val)).testBit t.val then w t else 0) =
          (if B.testBit t.val then w t else 0) + (if t = r then w r else 0) := by
        intro t
        have htb : (B ||| (1 <<< r.val)).testBit t.val = (B.testBit t.val || (t == r)) := by
          rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
          congr 1
          by_cases h : t = r
          · subst h; simp
          · have hne : r.val ≠ t.val := fun he => h (Fin.ext he.symm)
            simp [hne, h]
        rw [htb]
        by_cases htr : t = r
        · subst htr; simp [hBr]
        · simp [htr]
      simp_rw [hterm, Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq']
      simp
    linarith
  linarith [hdiff i hBi, hdiff j hBj]

/-- Base-case orientation rewrite: `a i * x i + b = evalPos n |a| (b - ∑ |a|) (v ^^^ o)`
where `o.testBit i ↔ a i < 0` and `x i = bitSign v i`. -/
theorem evalPos_xor_eq {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (o v : ℕ)
    (ho : ∀ i : Fin n, o.testBit i.val = true ↔ a i < 0) :
    evalPos n (fun i => |a i|) (b - ∑ i : Fin n, |a i|) (v ^^^ o) =
      (∑ i : Fin n, a i * bitSign v i.val) + b := by
  unfold evalPos bitSign
  have hterm : ∀ i : Fin n,
      (2 * (if (v ^^^ o).testBit i.val then |a i| else 0) - |a i|) =
        a i * (if v.testBit i.val then 1 else -1) := by
    intro i
    rw [Nat.testBit_xor]
    by_cases ha : a i < 0
    · have hoi : o.testBit i.val = true := (ho i).mpr ha
      rw [hoi, abs_of_neg ha]
      by_cases hv : v.testBit i.val = true
      · simp [hv]
      · simp [hv]; ring
    · have hoi : o.testBit i.val = false := by
        cases h : o.testBit i.val
        · rfl
        · exact absurd ((ho i).mp h) ha
      rw [hoi, abs_of_nonneg (not_lt.mp ha)]
      by_cases hv : v.testBit i.val = true
      · simp [hv]; ring
      · simp [hv]
  have hsum : (2 * ∑ i : Fin n, if (v ^^^ o).testBit i.val then |a i| else 0) -
        ∑ i : Fin n, |a i| =
      ∑ i : Fin n, a i * (if v.testBit i.val then 1 else -1) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => hterm i
  linarith

/-- One hyperplane is necessary to slice `Q_1` (the single edge). -/
theorem not_coversCube_one_zero : ¬ CoversCube 1 0 := by
  rintro ⟨_, _, hcov⟩
  obtain ⟨k, _⟩ := hcov (fun _ => -1) (fun _ => 1)
    (fun _ => Or.inl rfl) (fun _ => Or.inr rfl)
    ⟨0, by norm_num, fun i hi => absurd (Subsingleton.elim i 0) hi⟩
  exact Fin.elim0 k

/-- Zero hyperplanes slice no edge, so `¬ CoversCube n 0` for `n ≥ 1`. -/
theorem not_coversCube_zero {n : ℕ} (hn : 0 < n) : ¬ CoversCube n 0 := by
  rintro ⟨_, _, hcov⟩
  let j0 : Fin n := ⟨0, hn⟩
  obtain ⟨k, _⟩ := hcov (fun _ => -1) (fun i => if i = j0 then 1 else -1)
    (fun _ => Or.inl rfl) (fun i => by by_cases h : i = j0 <;> simp [h])
    ⟨j0, by simp; norm_num, fun i hi => by simp [hi]⟩
  exact Fin.elim0 k

end Hypercube110a
