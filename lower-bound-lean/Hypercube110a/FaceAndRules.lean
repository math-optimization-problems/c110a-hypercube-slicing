module
/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file ../LICENSE.
-/

public import Hypercube110a.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

open scoped BigOperators

/-!
# Face Restriction & Orientation Masks

Proves:
1. `CoversCube.mono_m` (padding with zero hyperplanes).
2. `CoversCube.toOriented` / `OrientedCover.toCoversCube`.
3. `OrientedCover.neg_of_popcnt_le` and `OrientedCover.pos_of_popcnt_ge` (derived by
   row negation / vertex complement duality).
-/

@[expose] public section

namespace Hypercube110a

/-- A real `m`-plane cover encoded directly by explicit orientation masks `o : Fin m → ℕ`. -/
def OrientedCover (n m : ℕ) (o : Fin m → ℕ) : Prop :=
  ∃ (w : Fin m → Fin n → ℝ) (c : Fin m → ℝ),
    (∀ p i, 0 ≤ w p i) ∧
    (∀ u v : ℕ, u < 2 ^ n → v < 2 ^ n →
      (∃ j : Fin n, u.testBit j.val ≠ v.testBit j.val ∧
        ∀ i : Fin n, i ≠ j → u.testBit i.val = v.testBit i.val) →
      ∃ p : Fin m,
        evalPos n (w p) (c p) (u ^^^ o p) * evalPos n (w p) (c p) (v ^^^ o p) < 0)

/-- Build a `Nat` bitmask from a predicate `P : Fin n → Prop` using `foldr (|||)`. -/
noncomputable def mkMask {n : ℕ} (P : Fin n → Prop) [DecidablePred P] : ℕ :=
  (List.finRange n).foldr (fun i acc => if P i then (1 <<< i.val) ||| acc else acc) 0

/-- Bit extraction for `mkMask`. -/
theorem testBit_mkMask {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (j : Fin n) :
    (mkMask P).testBit j.val = decide (P j) := by
  unfold mkMask
  have hgen : ∀ (l : List (Fin n)),
      (l.foldr (fun i acc => if P i then (1 <<< i.val) ||| acc else acc) 0).testBit j.val =
        decide (j ∈ l ∧ P j) := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldr_cons, List.mem_cons]
      by_cases hx : P x
      · simp only [hx, ↓reduceIte, Nat.testBit_or, ih]
        rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
        by_cases hxj : x = j
        · subst hxj; simp [hx]
        · have hne : x.val ≠ j.val := fun he => hxj (Fin.ext he)
          simp [hne, Ne.symm hxj]
      · simp only [hx, ↓reduceIte, ih]
        by_cases hxj : x = j
        · subst hxj; simp [hx]
        · simp [Ne.symm hxj]
  rw [hgen]
  simp [List.mem_finRange]

theorem mkMask_lt {n : ℕ} (P : Fin n → Prop) [DecidablePred P] : mkMask P < 2 ^ n := by
  unfold mkMask
  have hgen : ∀ (l : List (Fin n)),
      l.foldr (fun i acc => if P i then (1 <<< i.val) ||| acc else acc) 0 < 2 ^ n := by
    intro l
    induction l with
    | nil => simp
    | cons i xs ih =>
      simp only [List.foldr_cons]
      split_ifs
      · apply Nat.or_lt_two_pow
        · rw [Nat.shiftLeft_eq, one_mul]
          exact Nat.pow_lt_pow_right (by omega) i.isLt
        · exact ih
      · exact ih
  exact hgen _

/-- Padding: if `m₁ ≤ m₂` and `CoversCube n m₁`, then `CoversCube n m₂`. -/
theorem CoversCube.mono_m {n m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (h : CoversCube n m₁) :
    CoversCube n m₂ := by
  rcases h with ⟨a, b, hcov⟩
  refine ⟨fun k => if hk : k.val < m₁ then a ⟨k.val, hk⟩ else 0,
    fun k => if hk : k.val < m₁ then b ⟨k.val, hk⟩ else 0, ?_⟩
  intro u v hu hv hedge
  obtain ⟨k, hk⟩ := hcov u v hu hv hedge
  refine ⟨⟨k.val, lt_of_lt_of_le k.isLt hle⟩, ?_⟩
  simp only [k.isLt, ↓reduceDIte]
  exact hk

/-- Extract an `OrientedCover` from `CoversCube n m` (with every mask `< 2^n`). -/
theorem CoversCube.toOriented {n m : ℕ} (h : CoversCube n m) :
    ∃ o : Fin m → ℕ, (∀ p, o p < 2 ^ n) ∧ OrientedCover n m o := by
  classical
  rcases h with ⟨a, b, hcov⟩
  let o : Fin m → ℕ := fun p => mkMask (fun i : Fin n => a p i < 0)
  have ho_bit : ∀ (p : Fin m) (i : Fin n), (o p).testBit i.val = true ↔ a p i < 0 := by
    intro p i
    simp [o, testBit_mkMask]
  refine ⟨o, fun p => mkMask_lt _, fun p i => |a p i|, fun p => b p - ∑ i : Fin n, |a p i|,
    fun p i => abs_nonneg _, ?_⟩
  intro u v _ _ ⟨j, hne, heq⟩
  obtain ⟨k, hk⟩ := hcov (fun i => bitSign u i.val) (fun i => bitSign v i.val)
    (fun i => by unfold bitSign; split_ifs <;> simp)
    (fun i => by unfold bitSign; split_ifs <;> simp)
    ⟨j, by unfold bitSign; cases hu : u.testBit j.val <;> cases hv : v.testBit j.val <;> simp_all <;> norm_num,
      fun i hi => by unfold bitSign; rw [heq i hi]⟩
  refine ⟨k, ?_⟩
  rw [evalPos_xor_eq (a k) (b k) (o k) u (ho_bit k),
      evalPos_xor_eq (a k) (b k) (o k) v (ho_bit k)]
  exact hk

/-- Map a `{-1, 1}^n` vector to its bitmask `< 2^n`. -/
noncomputable def vecMask {n : ℕ} (x : Fin n → ℝ) : ℕ :=
  mkMask (fun i : Fin n => x i = 1)

theorem vecMask_lt {n : ℕ} (x : Fin n → ℝ) : vecMask x < 2 ^ n := by
  classical exact mkMask_lt _

theorem bitSign_vecMask {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, x i = -1 ∨ x i = 1) (i : Fin n) :
    bitSign (vecMask x) i.val = x i := by
  classical
  unfold bitSign vecMask
  rw [testBit_mkMask]
  rcases hx i with h | h
  · rw [h]; norm_num
  · simp [h]

/-- Convert an `OrientedCover` back to `CoversCube`. -/
theorem OrientedCover.toCoversCube {n m : ℕ} {o : Fin m → ℕ}
    (h : OrientedCover n m o) : CoversCube n m := by
  rcases h with ⟨w, c, _, hcov⟩
  let a : Fin m → Fin n → ℝ := fun p i => if (o p).testBit i.val then -w p i else w p i
  let b : Fin m → ℝ := fun p => c p + ∑ i : Fin n, w p i
  refine ⟨a, b, ?_⟩
  intro u v hu hv ⟨j, hne, heq⟩
  have heval : ∀ (p : Fin m) (x : Fin n → ℝ), (∀ i, x i = -1 ∨ x i = 1) →
      (∑ i : Fin n, a p i * x i + b p) = evalPos n (w p) (c p) (vecMask x ^^^ o p) := by
    intro p x hx
    unfold evalPos
    have hterm : ∀ i : Fin n,
        a p i * x i + w p i = 2 * (if (vecMask x ^^^ o p).testBit i.val then w p i else 0) := by
      intro i
      rw [← bitSign_vecMask hx i, Nat.testBit_xor]
      unfold a bitSign
      cases hv : (vecMask x).testBit i.val <;> cases ho : (o p).testBit i.val <;> simp <;> ring
    have hsum : (∑ i : Fin n, (a p i * x i + w p i)) =
        2 * ∑ i : Fin n, if (vecMask x ^^^ o p).testBit i.val then w p i else 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hterm i
    rw [Finset.sum_add_distrib] at hsum
    dsimp only [b]
    linarith
  obtain ⟨p, hp⟩ := hcov (vecMask u) (vecMask v) (vecMask_lt u) (vecMask_lt v)
    ⟨j, fun hb => hne (by rw [← bitSign_vecMask hu j, ← bitSign_vecMask hv j, bitSign, bitSign, hb]),
      fun i hi => by
        have h1 := bitSign_vecMask hu i
        have h2 := bitSign_vecMask hv i
        rw [heq i hi] at h1
        have h3 := h1.trans h2.symm
        unfold bitSign at h3
        cases hu' : (vecMask u).testBit i.val <;> cases hv' : (vecMask v).testBit i.val
        · rfl
        · rw [hu', hv'] at h3; norm_num at h3
        · rw [hu', hv'] at h3; norm_num at h3
        · rfl⟩
  refine ⟨p, ?_⟩
  rw [heval p u hu, heval p v hv]
  exact hp

/-- Complement duality for `evalPos`: negating all bits negates `evalPos` (with flipped offset). -/
theorem evalPos_complement {n : ℕ} (w : Fin n → ℝ) (c : ℝ) (y : ℕ) :
    evalPos n w (-(c + 2 * ∑ i : Fin n, w i)) (y ^^^ (2 ^ n - 1)) = -evalPos n w c y := by
  unfold evalPos
  have hbit : ∀ i : Fin n, (y ^^^ (2 ^ n - 1)).testBit i.val = !y.testBit i.val := by
    intro i
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    simp [i.isLt]
  have hsum : (∑ i : Fin n, if (y ^^^ (2 ^ n - 1)).testBit i.val then w i else 0) +
      (∑ i : Fin n, if y.testBit i.val then w i else 0) = ∑ i : Fin n, w i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hbit i]
    cases y.testBit i.val <;> simp
  linarith

/-- Face-restriction lower-sign bound: if `¬ CoversCube k (m - 1)` and `v < 2^n`,
then every plane satisfies `popcnt n v ≤ n - k → evalPos n (w p) (c p) v < 0`. -/
theorem OrientedCover.neg_of_popcnt_le {n m k : ℕ} {o : Fin m → ℕ}
    (ho_lt : ∀ p, o p < 2 ^ n)
    (hm : 1 ≤ m) (hkn : k ≤ n) (hno : ¬ CoversCube k (m - 1))
    (w : Fin m → Fin n → ℝ) (c : Fin m → ℝ) (hw : ∀ p i, 0 ≤ w p i)
    (hcov : ∀ u v : ℕ, u < 2 ^ n → v < 2 ^ n →
      (∃ j : Fin n, u.testBit j.val ≠ v.testBit j.val ∧
        ∀ i : Fin n, i ≠ j → u.testBit i.val = v.testBit i.val) →
      ∃ p : Fin m,
        evalPos n (w p) (c p) (u ^^^ o p) * evalPos n (w p) (c p) (v ^^^ o p) < 0)
    (p : Fin m) {v : ℕ} (hv_lt : v < 2 ^ n) (hv : popcnt n v ≤ n - k) :
    evalPos n (w p) (c p) v < 0 := by
  classical
  by_contra hge
  push Not at hge
  apply hno
  -- Choose k coordinates where v.testBit i = false
  let Z : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter fun i => v.testBit i.val = false
  have hZcard : k ≤ Z.card := by
    have hcomp : popcnt n v + Z.card = n := by
      unfold popcnt Z
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i => v.testBit i.val = true)
      have heq_f : ((Finset.univ : Finset (Fin n)).filter fun i => ¬ v.testBit i.val = true) =
          (Finset.univ : Finset (Fin n)).filter fun i => v.testBit i.val = false := by
        ext i; simp
      rw [heq_f, Finset.card_univ, Fintype.card_fin] at this
      exact this
    omega
  obtain ⟨T, hTZ, hTcard⟩ := Finset.exists_subset_card_eq hZcard
  let e : Fin k ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  let emb : Fin k → Fin n := fun t => (e t).val
  let skip : Fin (m - 1) → Fin m := fun q =>
    if q.val < p.val then ⟨q.val, by omega⟩ else ⟨q.val + 1, by omega⟩
  have hsurj_ne : ∀ r : Fin m, r ≠ p → ∃ q : Fin (m - 1), skip q = r := fun r hr => by
    by_cases hlt : r.val < p.val
    · refine ⟨⟨r.val, by omega⟩, ?_⟩; dsimp only [skip]; simp [hlt]
    · have hgt : p.val < r.val := by have := Fin.val_ne_of_ne hr; omega
      refine ⟨⟨r.val - 1, by omega⟩, ?_⟩
      dsimp only [skip]
      have hcond : ¬ (r.val - 1 < p.val) := by omega
      simp only [hcond, ↓reduceIte]
      exact Fin.ext (by dsimp; omega)
  -- Lift z ∈ {-1, 1}^k to a vertex bitmask on Q_n (in p's orientation, then XOR by o p)
  let liftY : (Fin k → ℝ) → ℕ := fun z =>
    mkMask (fun i : Fin n =>
      if hi : i ∈ T then z (e.symm ⟨i, hi⟩) = 1 else v.testBit i.val = true)
  let liftU : (Fin k → ℝ) → ℕ := fun z => liftY z ^^^ o p
  have hliftY_lt : ∀ z, liftY z < 2 ^ n := fun z => mkMask_lt _
  have hliftY_sub : ∀ z, v &&& liftY z = v := fun z => by
    apply Nat.eq_of_testBit_eq
    intro idx
    rw [Nat.testBit_and]
    by_cases hlt : idx < n
    · let i : Fin n := ⟨idx, hlt⟩
      have hsub_i : (v.testBit i.val && (liftY z).testBit i.val) = v.testBit i.val := by
        dsimp only [liftY]
        rw [testBit_mkMask]
        by_cases hi : i ∈ T
        · have hvi : v.testBit i.val = false := (Finset.mem_filter.mp (hTZ hi)).2
          simp [hvi]
        · simp only [hi, ↓reduceDIte]
          cases hvi : v.testBit i.val <;> simp
      exact hsub_i
    · have hvi : v.testBit idx = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hv_lt (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hvi]
  have hliftY_ge : ∀ z, 0 ≤ evalPos n (w p) (c p) (liftY z) := fun z =>
    hge.trans (evalPos_mono (hw p) (c p) (hliftY_sub z))
  -- Define remaining m - 1 affine hyperplanes on Q_k
  let a' : Fin (m - 1) → Fin k → ℝ := fun q t =>
    let r := skip q
    if (o p ^^^ o r).testBit (emb t).val then -w r (emb t) else w r (emb t)
  let b' : Fin (m - 1) → ℝ := fun q =>
    let r := skip q
    c r + 2 * (∑ i : Fin n, if i ∉ T ∧ (v ^^^ o p ^^^ o r).testBit i.val then w r i else 0) +
      ∑ t : Fin k, w r (emb t)
  have heval' : ∀ (q : Fin (m - 1)) (z : Fin k → ℝ), (∀ t, z t = -1 ∨ z t = 1) →
      (∑ t : Fin k, a' q t * z t + b' q) =
        evalPos n (w (skip q)) (c (skip q)) (liftU z ^^^ o (skip q)) := by
    intro q z hz
    set r := skip q
    unfold evalPos
    have hsplit : (∑ i : Fin n, if (liftU z ^^^ o r).testBit i.val then w r i else 0) =
        (∑ i ∈ T, if (liftU z ^^^ o r).testBit i.val then w r i else 0) +
        (∑ i ∈ Tᶜ, if (liftU z ^^^ o r).testBit i.val then w r i else 0) :=
      (Finset.sum_add_sum_compl T _).symm
    have hcompl : (∑ i ∈ Tᶜ, if (liftU z ^^^ o r).testBit i.val then w r i else 0) =
        ∑ i : Fin n, if i ∉ T ∧ (v ^^^ o p ^^^ o r).testBit i.val then w r i else 0 := by
      have : (∑ i : Fin n, if i ∉ T ∧ (v ^^^ o p ^^^ o r).testBit i.val then w r i else 0) =
          ∑ i ∈ Tᶜ, if (v ^^^ o p ^^^ o r).testBit i.val then w r i else 0 := by
        rw [show Tᶜ = (Finset.univ : Finset (Fin n)).filter (fun i => i ∉ T) by ext i; simp,
          Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h1 : i ∉ T <;> by_cases h2 : (v ^^^ o p ^^^ o r).testBit i.val = true <;> simp [h1, h2]
      rw [this]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiT : i ∉ T := Finset.mem_compl.mp hi
      have hb : (liftU z ^^^ o r).testBit i.val = (v ^^^ o p ^^^ o r).testBit i.val := by
        dsimp only [liftU, liftY]
        simp only [Nat.testBit_xor, testBit_mkMask, hiT, ↓reduceDIte]
        cases v.testBit i.val <;> simp
      rw [hb]
    have hTsum : 2 * (∑ i ∈ T, if (liftU z ^^^ o r).testBit i.val then w r i else 0) =
        (∑ t : Fin k, a' q t * z t) + ∑ t : Fin k, w r (emb t) := by
      have hre : (∑ i ∈ T, if (liftU z ^^^ o r).testBit i.val then w r i else 0) =
          ∑ t : Fin k, if (liftU z ^^^ o r).testBit (emb t).val then w r (emb t) else 0 := by
        symm
        exact Finset.sum_nbij (fun t => emb t) (fun t _ => (e t).property)
          (fun s _ t _ h => e.injective (Subtype.ext h))
          (fun i hi => ⟨e.symm ⟨i, hi⟩, Finset.mem_univ _, by simp [emb]⟩)
          (fun _ _ => rfl)
      rw [hre, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hmem : emb t ∈ T := (e t).property
      have hb : (liftU z ^^^ o r).testBit (emb t).val =
          (decide (z t = 1) != (o p ^^^ o r).testBit (emb t).val) := by
        dsimp only [liftU, liftY]
        simp only [Nat.testBit_xor, testBit_mkMask, hmem, ↓reduceDIte,
          show e.symm ⟨emb t, hmem⟩ = t by exact e.symm_apply_apply t]
        cases decide (z t = 1) <;> cases (o p).testBit (emb t).val <;> cases (o r).testBit (emb t).val <;> rfl
      rw [hb]
      dsimp only [a']
      rcases hz t with hzt | hzt
      · rw [hzt]
        have hf : decide ((-1 : ℝ) = 1) = false := decide_eq_false (by norm_num)
        rw [hf]
        cases (o p ^^^ o r).testBit (emb t).val <;> simp <;> ring
      · rw [hzt]
        have ht : decide ((1 : ℝ) = 1) = true := decide_eq_true rfl
        rw [ht]
        cases (o p ^^^ o r).testBit (emb t).val <;> simp <;> ring
    rw [hsplit, hcompl]
    dsimp only [b']
    linarith
  refine ⟨a', b', ?_⟩
  intro u' v' hu' hv' ⟨t0, ht_ne, ht_eq⟩
  have hdiff_bit : ∀ i : Fin n, i ≠ emb t0 → (liftU u').testBit i.val = (liftU v').testBit i.val := by
    intro i hi
    dsimp only [liftU, liftY]
    simp only [Nat.testBit_xor, testBit_mkMask]
    by_cases hiT : i ∈ T
    · simp only [hiT, ↓reduceDIte]
      have hne_t : e.symm ⟨i, hiT⟩ ≠ t0 := fun he => hi (by
        have := congrArg (fun t => (e t).val) he
        simpa [emb] using this)
      rw [ht_eq _ hne_t]
    · simp only [hiT, ↓reduceDIte]
  have hne_bit : (liftU u').testBit (emb t0).val ≠ (liftU v').testBit (emb t0).val := by
    dsimp only [liftU, liftY]
    simp only [Nat.testBit_xor, testBit_mkMask]
    simp only [show e.symm ⟨emb t0, (e t0).property⟩ = t0 by exact e.symm_apply_apply t0]
    have hmem : emb t0 ∈ T := (e t0).property
    simp only [hmem, ↓reduceDIte]
    intro he
    rcases hu' t0 with hu1 | hu1 <;> rcases hv' t0 with hv1 | hv1
    · exact ht_ne (hu1.trans hv1.symm)
    · have h1 : decide (u' t0 = 1) = false := decide_eq_false (by linarith)
      have h2 : decide (v' t0 = 1) = true := decide_eq_true hv1
      rw [h1, h2] at he
      cases (o p).testBit (emb t0).val <;> simp at he
    · have h1 : decide (u' t0 = 1) = true := decide_eq_true hu1
      have h2 : decide (v' t0 = 1) = false := decide_eq_false (by linarith)
      rw [h1, h2] at he
      cases (o p).testBit (emb t0).val <;> simp at he
    · exact ht_ne (hu1.trans hv1.symm)
  have hlt_op : ∀ z, liftU z < 2 ^ n := fun z => Nat.xor_lt_two_pow (hliftY_lt z) (ho_lt p)
  obtain ⟨r, hr⟩ := hcov (liftU u') (liftU v') (hlt_op u') (hlt_op v') ⟨emb t0, hne_bit, hdiff_bit⟩
  have hne_rp : r ≠ p := by
    intro he
    subst he
    have h1 : 0 ≤ evalPos n (w r) (c r) (liftU u' ^^^ o r) := by
      have hx : liftU u' ^^^ o r = liftY u' := by dsimp only [liftU]; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      rw [hx]; exact hliftY_ge u'
    have h2 : 0 ≤ evalPos n (w r) (c r) (liftU v' ^^^ o r) := by
      have hx : liftU v' ^^^ o r = liftY v' := by dsimp only [liftU]; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      rw [hx]; exact hliftY_ge v'
    linarith [mul_nonneg h1 h2]
  obtain ⟨q, hq⟩ := hsurj_ne r hne_rp
  refine ⟨q, ?_⟩
  rw [heval' q u' hu', heval' q v' hv', hq]
  exact hr

/-- Dual face-restriction upper-sign bound: `popcnt n v ≥ k → 0 < evalPos n (w p) (c p) v`. -/
theorem OrientedCover.pos_of_popcnt_ge {n m k : ℕ} {o : Fin m → ℕ}
    (ho_lt : ∀ p, o p < 2 ^ n)
    (hm : 1 ≤ m) (hkn : k ≤ n) (hno : ¬ CoversCube k (m - 1))
    (w : Fin m → Fin n → ℝ) (c : Fin m → ℝ) (hw : ∀ p i, 0 ≤ w p i)
    (hcov : ∀ u v : ℕ, u < 2 ^ n → v < 2 ^ n →
      (∃ j : Fin n, u.testBit j.val ≠ v.testBit j.val ∧
        ∀ i : Fin n, i ≠ j → u.testBit i.val = v.testBit i.val) →
      ∃ p : Fin m,
        evalPos n (w p) (c p) (u ^^^ o p) * evalPos n (w p) (c p) (v ^^^ o p) < 0)
    (p : Fin m) {v : ℕ} (hv_lt : v < 2 ^ n) (hv : k ≤ popcnt n v) :
    0 < evalPos n (w p) (c p) v := by
  let M : ℕ := 2 ^ n - 1
  let o' : Fin m → ℕ := fun r => o r ^^^ M
  let c' : Fin m → ℝ := fun r => -(c r + 2 * ∑ i : Fin n, w r i)
  have ho'_lt : ∀ r, o' r < 2 ^ n := fun r =>
    Nat.xor_lt_two_pow (ho_lt r) (Nat.sub_lt (Nat.pow_pos (by omega)) (by omega))
  have hcov' : ∀ u v : ℕ, u < 2 ^ n → v < 2 ^ n →
      (∃ j : Fin n, u.testBit j.val ≠ v.testBit j.val ∧
        ∀ i : Fin n, i ≠ j → u.testBit i.val = v.testBit i.val) →
      ∃ r : Fin m,
        evalPos n (w r) (c' r) (u ^^^ o' r) * evalPos n (w r) (c' r) (v ^^^ o' r) < 0 := by
    intro u v hu hv' hedge
    obtain ⟨r, hr⟩ := hcov u v hu hv' hedge
    refine ⟨r, ?_⟩
    have hx : ∀ t : ℕ, evalPos n (w r) (c' r) (t ^^^ o' r) = -evalPos n (w r) (c r) (t ^^^ o r) := by
      intro t
      have heq : t ^^^ o' r = (t ^^^ o r) ^^^ M := by dsimp only [o']; rw [Nat.xor_assoc]
      rw [heq]; exact evalPos_complement (w r) (c r) (t ^^^ o r)
    rw [hx u, hx v]
    linarith
  have hv'_lt : v ^^^ M < 2 ^ n :=
    Nat.xor_lt_two_pow hv_lt (Nat.sub_lt (Nat.pow_pos (by omega)) (by omega))
  have hpop : popcnt n (v ^^^ M) ≤ n - k := by
    have hcomp : popcnt n v + popcnt n (v ^^^ M) = n := by
      unfold popcnt
      have hb : ∀ i : Fin n, (v ^^^ M).testBit i.val = !v.testBit i.val := fun i => by
        rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]; simp [i.isLt]
      have hf : ((Finset.univ : Finset (Fin n)).filter fun i => (v ^^^ M).testBit i.val = true) =
          (Finset.univ : Finset (Fin n)).filter fun i => ¬ (v.testBit i.val = true) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hb i]; simp
      rw [hf]
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i => v.testBit i.val = true)
      simpa [Finset.card_univ, Fintype.card_fin] using this
    omega
  have hneg := OrientedCover.neg_of_popcnt_le ho'_lt hm hkn hno w c' hw hcov' p hv'_lt hpop
  have hcomp_eq : evalPos n (w p) (c' p) (v ^^^ M) = -evalPos n (w p) (c p) v :=
    evalPos_complement (w p) (c p) v
  linarith

end Hypercube110a
