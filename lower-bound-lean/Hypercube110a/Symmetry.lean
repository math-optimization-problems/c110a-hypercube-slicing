module
/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file ../LICENSE.
-/

public import Hypercube110a.Checker

/-!
# Symmetry Invariance & Backward-Induction Prefix Completeness

Proves that `ValidLayerSystem n m k o` is preserved by:
1. Row permutation (`rowPerm : Fin m → Fin m` bijective),
2. Row negation / complement (`base : ℕ`, XORing every column mask by `base`),
3. Column permutation (`colPerm : Fin n → Fin n` bijective),
4. Column reflection (`cf : ℕ`, complementing selected columns).

Then proves `prefixExcluded_of_checkMatrix`, `prefixExcluded_of_pointwise_trans`,
and `checkTransSub_pointwise` for backward induction from complete `n`-column
classes to the empty prefix `[]`.
-/

@[expose] public section

namespace Hypercube110a

/-- A column prefix `pref : List ℕ` is excluded at `(n, m, k)` if no valid oriented system
agrees with `pref` on its first `pref.length` columns. -/
def PrefixExcluded (n m k : ℕ) (pref : List ℕ) : Prop :=
  ∀ o : Fin m → ℕ,
    (∀ j : ℕ, (hj : j < pref.length) → ∀ p : Fin m,
      (o p).testBit j = (pref.getD j 0).testBit p.val) →
    ¬ ValidLayerSystem n m k o

/-- If the empty prefix is excluded, then `¬ CoversCube n m` (assuming `¬ CoversCube k (m - 1)`). -/
theorem not_coversCube_of_prefixExcluded_nil {n m k : ℕ}
    (hm : 1 ≤ m) (hkn : k ≤ n) (hno : ¬ CoversCube k (m - 1))
    (h : PrefixExcluded n m k []) :
    ¬ CoversCube n m := by
  intro hc
  obtain ⟨o, hv⟩ := hc.toValidLayerSystem hm hkn hno
  exact h o (fun _ hj => by simp at hj) hv

/-- Check whether `perm : List ℕ` is a valid permutation of `0..len-1`. -/
def isPerm (len : ℕ) (perm : List ℕ) : Bool :=
  perm.length == len && (List.range len).all (fun x => perm.contains x)

/-- Apply witness `(rowPerm, base, colPerm, cf)` to column list `ext` of length `d`:
  1. `xcol[j] := (ext[j] ^^^ base) ^^^ (if cf.testBit j then (1 <<< m) - 1 else 0)`
  2. Permute rows: bit `r` of output col = bit `rowPerm[r]` of `xcol[j]`
  3. Permute columns: `out[idx] := mapped[colPerm[idx]]` -/
def applySymCols (m d : ℕ) (ext : List ℕ) (rowPerm : List ℕ) (base : ℕ) (colPerm : List ℕ) (cf : ℕ) :
    List ℕ :=
  let allM := (1 <<< m) - 1
  (List.range d).map fun idx =>
    let j := colPerm.getD idx 0
    let v0 := (ext.getD j 0) ^^^ base
    let v := if cf.testBit j then v0 ^^^ allM else v0
    (List.range m).foldr (fun r acc => if v.testBit (rowPerm.getD r 0) then (1 <<< r) ||| acc else acc) 0

/-- Check one transition entry `(pref, c, canIdx, rowPerm, base, colPerm, cf)`. -/
def checkOneTrans (m d : ℕ) (dst : List (List ℕ)) (pref : List ℕ) (c : ℕ)
    (canIdx : ℕ) (rowPerm : List ℕ) (base : ℕ) (colPerm : List ℕ) (cf : ℕ) : Bool :=
  isPerm m rowPerm &&
  isPerm (d + 1) colPerm &&
  base < 2 ^ m &&
  canIdx < dst.length &&
  applySymCols m (d + 1) (pref ++ [c]) rowPerm base colPerm cf == dst.getD canIdx []

/-- Check a contiguous slice `[lo, lo + slice.length)` of transitions for level `d → d + 1`. -/
def checkTransSub (m d : ℕ) (src dst : List (List ℕ)) (lo : ℕ)
    (slice : List (ℕ × ℕ × ℕ × List ℕ × ℕ × List ℕ × ℕ)) : Bool :=
  let half := 1 <<< (m - 1)
  (List.range slice.length).all fun off =>
    let t := lo + off
    let si := t / half
    let c := t % half
    let (si', c', canIdx, rp, base, cp, cf) := slice.getD off (0, 0, 0, [], 0, [], 0)
    si' == si && c' == c &&
    checkOneTrans m d dst (src.getD si []) c canIdx rp base cp cf

/-- Check `cols` matches `rows` (transpose of `m × n` bit matrix, each row `< 2^n`). -/
def checkColsMatchRows (n m : ℕ) (cols rows : List ℕ) : Bool :=
  cols.length == n && rows.length == m &&
  rows.all (fun r => r < 2 ^ n) &&
  (List.range n).all fun j =>
    (List.range m).all fun p =>
      (rows.getD p 0).testBit j == (cols.getD j 0).testBit p

private theorem lt_two_pow_of_testBit_false {x m : ℕ} (h : ∀ t ≥ m, x.testBit t = false) :
    x < 2 ^ m := by
  induction m generalizing x with
  | zero =>
    have hx : x = 0 := by
      apply Nat.eq_of_testBit_eq; intro t
      rw [Nat.zero_testBit]; exact h t (Nat.zero_le _)
    omega
  | succ m ih =>
    have hd : x / 2 < 2 ^ m := ih fun t ht => by
      rw [← Nat.testBit_succ]; exact h (t + 1) (by omega)
    rw [Nat.pow_succ]; omega

private theorem testBit_foldr_mask (l : List ℕ) (f : ℕ → Bool) (v : ℕ) :
    (l.foldr (fun x acc => if f x then (1 <<< x) ||| acc else acc) 0).testBit v =
      (decide (v ∈ l) && f v) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, List.mem_cons]
    by_cases hx : f x = true
    · rw [ite_eq_left hx, Nat.testBit_or, ih, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
      by_cases hxv : x = v
      · subst hxv; simp [hx]
      · simp [hxv, Ne.symm hxv]
    · have hxf : f x = false := Bool.eq_false_iff.mpr hx
      rw [ite_eq_right (by simp [hxf]), ih]
      by_cases hxv : x = v
      · subst hxv; simp [hxf]
      · simp [Ne.symm hxv]

private theorem testBit_foldr_mask_dite {m : ℕ} (l : List ℕ) (g : (x : ℕ) → x < m → Bool)
    (v : Fin m) :
    (l.foldr (fun x acc =>
      if hx : x < m then if g x hx then (1 <<< x) ||| acc else acc else acc) 0).testBit v.val =
      (decide (v.val ∈ l) && g v.val v.isLt) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, List.mem_cons]
    by_cases hx : x < m
    · rw [dite_eq_left hx]
      by_cases hg : g x hx = true
      · rw [ite_eq_left hg, Nat.testBit_or, ih, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
        by_cases hxv : x = v.val
        · subst hxv; simp [hg]
        · simp [hxv, Ne.symm hxv]
      · have hgf : g x hx = false := Bool.eq_false_iff.mpr hg
        rw [ite_eq_right (by simp [hgf]), ih]
        by_cases hxv : x = v.val
        · subst hxv; simp [hgf]
        · simp [Ne.symm hxv]
    · rw [dite_eq_right hx, ih]
      have hxv : x ≠ v.val := fun he => hx (he ▸ v.isLt)
      simp [Ne.symm hxv]

private theorem foldr_mask_lt {n : ℕ} (l : List ℕ) (f : ℕ → Bool) (hl : ∀ x ∈ l, x < n) :
    l.foldr (fun idx acc => if f idx then (1 <<< idx) ||| acc else acc) 0 < 2 ^ n := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons]
    have hx : x < n := hl x List.mem_cons_self
    have hxs := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    split_ifs
    · rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by omega) hx) hxs
    · exact hxs

private theorem foldr_mask_dite_lt {m : ℕ} (l : List ℕ) (g : (x : ℕ) → x < m → Bool)
    (hl : ∀ x ∈ l, x < m) :
    l.foldr (fun x acc =>
      if hx : x < m then if g x hx then (1 <<< x) ||| acc else acc else acc) 0 < 2 ^ m := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons]
    have hx : x < m := hl x List.mem_cons_self
    have hxs := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    rw [dite_eq_left hx]
    split_ifs
    · rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by omega) hx) hxs
    · exact hxs

private theorem isPerm_equiv {len : ℕ} {perm : List ℕ} (hp : isPerm len perm = true) :
    ∃ e : Fin len ≃ Fin len, ∀ i : Fin len, (e i).val = perm.getD i.val 0 := by
  unfold isPerm at hp
  have hlen : perm.length = len := of_decide_eq_true ((Bool.and_eq_true _ _).mp hp).1
  have hall : ∀ x < len, x ∈ perm := by
    intro x hx
    have h := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hp).2 x (List.mem_range.mpr hx)
    simpa [List.contains_iff_mem] using h
  have hsub : ∀ x ∈ perm, x < len := by
    intro x hx
    by_contra hge
    have hnodup_range : (List.range len).Nodup := List.nodup_range
    have hcard_le : (List.range len).toFinset.card ≤ perm.toFinset.card := by
      refine Finset.card_le_card fun y hy => ?_
      rw [List.mem_toFinset] at hy ⊢
      exact hall y (List.mem_range.mp hy)
    have hrange_card : (List.range len).toFinset.card = len := by
      rw [List.toFinset_card_of_nodup hnodup_range, List.length_range]
    have hperm_card : perm.toFinset.card ≤ len := by
      calc perm.toFinset.card ≤ perm.length := List.toFinset_card_le perm
        _ = len := hlen
    have hset_eq : (List.range len).toFinset = perm.toFinset :=
      Finset.eq_of_subset_of_card_le (fun y hy => by
        rw [List.mem_toFinset] at hy ⊢
        exact hall y (List.mem_range.mp hy)) (by omega)
    have hxin : x ∈ (List.range len).toFinset := hset_eq ▸ List.mem_toFinset.mpr hx
    exact hge (List.mem_range.mp (List.mem_toFinset.mp hxin))
  let f : Fin len → Fin len := fun i =>
    ⟨perm.getD i.val 0, by
      have hi : i.val < perm.length := by omega
      have hmem : perm[i.val] ∈ perm := List.getElem_mem hi
      have hget : perm.getD i.val 0 = perm[i.val] := by
        simp [List.getD_eq_getElem?_getD, hi]
      rw [hget]
      exact hsub _ hmem⟩
  have hsurj : Function.Surjective f := fun y => by
    have hmem : y.val ∈ perm := hall y.val y.isLt
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
    refine ⟨⟨idx, by omega⟩, Fin.ext ?_⟩
    simp only [f, List.getD_eq_getElem?_getD, hidx, List.getElem?_eq_getElem, Option.getD_some, heq]
  have hinj : Function.Injective f := Finite.injective_iff_surjective.mpr hsurj
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun _ => rfl⟩

/-- Permute bits of `v < 2^n` via `e : Fin n ≃ Fin n`: bit `(e i).val` of output equals `v.testBit i.val`. -/
private def permBits (n : ℕ) (e : Fin n ≃ Fin n) (v : ℕ) : ℕ :=
  (List.range n).foldr (fun j acc =>
    if hj : j < n then
      if v.testBit (e.symm ⟨j, hj⟩).val then (1 <<< j) ||| acc else acc
    else acc) 0

private theorem permBits_lt {n : ℕ} (e : Fin n ≃ Fin n) (v : ℕ) : permBits n e v < 2 ^ n :=
  foldr_mask_dite_lt (List.range n) (fun j hj => v.testBit (e.symm ⟨j, hj⟩).val)
    (fun _ h => List.mem_range.mp h)

private theorem permBits_testBit {n : ℕ} (e : Fin n ≃ Fin n) (v : ℕ) (j : Fin n) :
    (permBits n e v).testBit j.val = v.testBit (e.symm j).val := by
  unfold permBits
  rw [testBit_foldr_mask_dite (List.range n) (fun k hk => v.testBit (e.symm ⟨k, hk⟩).val) j]
  simp [List.mem_range, j.isLt]

private theorem evalPos_permBits {n : ℕ} (e : Fin n ≃ Fin n) (w : Fin n → ℝ) (c : ℝ) (v : ℕ) :
    evalPos n (fun i => w (e i)) c v = evalPos n w c (permBits n e v) := by
  unfold evalPos
  congr 1; congr 1
  refine Fintype.sum_equiv e
    (fun i => if v.testBit i.val then w (e i) else 0)
    (fun j => if (permBits n e v).testBit j.val then w j else 0) fun i => ?_
  rw [permBits_testBit, Equiv.symm_apply_apply]

private theorem popcnt_permBits {n : ℕ} (e : Fin n ≃ Fin n) (v : ℕ) :
    popcnt n (permBits n e v) = popcnt n v := by
  unfold popcnt
  refine Finset.card_bij (fun j _ => e.symm j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rwa [← permBits_testBit e v j]
  · intro j₁ _ j₂ _ h; exact e.symm.injective h
  · intro i hi
    refine ⟨e i, ?_, Equiv.symm_apply_apply e i⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [permBits_testBit, Equiv.symm_apply_apply]
    exact hi

/-- Symmetry transform on a full orientation `o : Fin m → ℕ` induced by `(rowPerm, base, colPerm, cf)`
acting on the first `d` columns (fixing columns `d..n-1`). -/
theorem validLayerSystem_sym {n m k d : ℕ} (hd : d ≤ n) (hkn : k ≤ n)
    {rowPerm : List ℕ} (hrp : isPerm m rowPerm = true)
    {colPerm : List ℕ} (hcp : isPerm d colPerm = true)
    {base cf : ℕ}
    {o : Fin m → ℕ} (hvalid : ValidLayerSystem n m k o) :
    ∃ o' : Fin m → ℕ,
      ValidLayerSystem n m k o' ∧
      ∀ idx : ℕ, idx < d → ∀ r : Fin m,
        (o' r).testBit idx =
          (((applySymCols m d
            ((List.range d).map fun j =>
              (List.range m).foldr (fun p acc =>
                if hpm : p < m then
                  if (o ⟨p, hpm⟩).testBit j then (1 <<< p) ||| acc else acc
                else acc) 0)
            rowPerm base colPerm cf).getD idx 0).testBit r.val) := by
  obtain ⟨rperm, hrperm⟩ := isPerm_equiv hrp
  obtain ⟨cpermD, hcpermD⟩ := isPerm_equiv hcp
  obtain ⟨ho_lt, w, c, hw, hneg, hpos, hcov⟩ := hvalid
  let cpermFun : Fin n → Fin n := fun i =>
    if hi : i.val < d then ⟨(cpermD ⟨i.val, hi⟩).val, lt_of_lt_of_le (cpermD ⟨i.val, hi⟩).isLt hd⟩ else i
  have hcperm_inj : Function.Injective cpermFun := by
    intro a b hab
    dsimp only [cpermFun] at hab
    by_cases ha : a.val < d <;> by_cases hb : b.val < d
    · simp only [ha, hb, ↓reduceDIte] at hab
      have hval := congrArg Fin.val hab
      exact Fin.ext (by simpa using congrArg Fin.val (cpermD.injective (Fin.ext hval)))
    · simp only [ha, hb, ↓reduceDIte] at hab
      have h1 : (cpermD ⟨a.val, ha⟩).val < d := (cpermD ⟨a.val, ha⟩).isLt
      have h2 : (cpermD ⟨a.val, ha⟩).val = b.val := congrArg Fin.val hab
      omega
    · simp only [ha, hb, ↓reduceDIte] at hab
      have h1 : (cpermD ⟨b.val, hb⟩).val < d := (cpermD ⟨b.val, hb⟩).isLt
      have h2 : a.val = (cpermD ⟨b.val, hb⟩).val := congrArg Fin.val hab
      omega
    · simp only [ha, hb, ↓reduceDIte] at hab; exact hab
  let cperm : Fin n ≃ Fin n :=
    Equiv.ofBijective cpermFun ⟨hcperm_inj, Finite.injective_iff_surjective.mp hcperm_inj⟩
  let o' : Fin m → ℕ := fun r =>
    (List.range n).foldr (fun idx acc =>
      if hidx : idx < n then
        let j := (cperm ⟨idx, hidx⟩).val
        if xor (xor ((o (rperm r)).testBit j) (base.testBit (rperm r).val)) (cf.testBit j)
        then (1 <<< idx) ||| acc else acc
      else acc) 0
  have ho'_lt : ∀ r, o' r < 2 ^ n := fun r =>
    foldr_mask_dite_lt (List.range n)
      (fun idx hidx =>
        let j := (cperm ⟨idx, hidx⟩).val
        xor (xor ((o (rperm r)).testBit j) (base.testBit (rperm r).val)) (cf.testBit j))
      (fun _ h => List.mem_range.mp h)
  have ho'_bit : ∀ (r : Fin m) (idx : Fin n),
      (o' r).testBit idx.val =
        xor (xor ((o (rperm r)).testBit (cperm idx).val) (base.testBit (rperm r).val))
          (cf.testBit (cperm idx).val) := by
    intro r idx
    unfold o'
    rw [testBit_foldr_mask_dite (List.range n)
      (fun t ht =>
        let j := (cperm ⟨t, ht⟩).val
        xor (xor ((o (rperm r)).testBit j) (base.testBit (rperm r).val)) (cf.testBit j))
      idx]
    simp [List.mem_range, idx.isLt]
  have hpop_comp : ∀ v : ℕ, popcnt n (v ^^^ (2 ^ n - 1)) = n - popcnt n v := by
    intro v
    unfold popcnt
    have hfilt : ((Finset.univ : Finset (Fin n)).filter fun i => (v ^^^ (2 ^ n - 1)).testBit i.val) =
        ((Finset.univ : Finset (Fin n)).filter fun i => v.testBit i.val)ᶜ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
        Nat.testBit_xor, Nat.testBit_two_pow_sub_one, i.isLt, decide_true]
      cases v.testBit i.val <;> simp
    rw [hfilt, Finset.card_compl, Fintype.card_fin]
  have hcomp_lt : ∀ v : ℕ, v < 2 ^ n → v ^^^ (2 ^ n - 1) < 2 ^ n := fun v hv =>
    Nat.xor_lt_two_pow hv (by have := Nat.two_pow_pos n; omega)
  let c' : Fin m → ℝ := fun r =>
    if base.testBit (rperm r).val then
      -(c (rperm r) + 2 * ∑ i : Fin n, w (rperm r) i)
    else c (rperm r)
  have heval_c' : ∀ (r : Fin m) (v : ℕ),
      evalPos n (fun i => w (rperm r) (cperm i)) (c' r) v =
        if base.testBit (rperm r).val then
          -evalPos n (w (rperm r)) (c (rperm r)) (permBits n cperm v ^^^ (2 ^ n - 1))
        else evalPos n (w (rperm r)) (c (rperm r)) (permBits n cperm v) := by
    intro r v
    have hsum_eq : (∑ i : Fin n, w (rperm r) (cperm i)) = ∑ j : Fin n, w (rperm r) j :=
      Fintype.sum_equiv cperm (fun i => w (rperm r) (cperm i)) (fun j => w (rperm r) j) fun _ => rfl
    dsimp only [c']
    by_cases hbp : base.testBit (rperm r).val = true
    · rw [ite_eq_left hbp, ite_eq_left hbp, evalPos_permBits, ← evalPos_complement,
        Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    · rw [ite_eq_right hbp, ite_eq_right hbp, evalPos_permBits]
  refine ⟨o', ?_, ?_⟩
  · refine ⟨ho'_lt, fun r i => w (rperm r) (cperm i), c',
      fun r i => hw (rperm r) (cperm i), ?_, ?_, ?_⟩
    · intro r v hv_lt hv
      rw [heval_c']
      by_cases hbp : base.testBit (rperm r).val = true
      · rw [ite_eq_left hbp]
        have hple : popcnt n v ≤ n := by
          unfold popcnt
          calc ((Finset.univ : Finset (Fin n)).filter _).card ≤ (Finset.univ : Finset (Fin n)).card :=
                Finset.card_filter_le _ _
            _ = n := Fintype.card_fin n
        have hpv := hpos (rperm r) (permBits n cperm v ^^^ (2 ^ n - 1))
          (hcomp_lt _ (permBits_lt cperm v))
          (by rw [hpop_comp, popcnt_permBits]; omega)
        linarith
      · rw [ite_eq_right hbp]
        exact hneg (rperm r) (permBits n cperm v) (permBits_lt cperm v) (by rwa [popcnt_permBits])
    · intro r v hv_lt hv
      rw [heval_c']
      by_cases hbp : base.testBit (rperm r).val = true
      · rw [ite_eq_left hbp]
        have hnv := hneg (rperm r) (permBits n cperm v ^^^ (2 ^ n - 1))
          (hcomp_lt _ (permBits_lt cperm v))
          (by rw [hpop_comp, popcnt_permBits]; omega)
        linarith
      · rw [ite_eq_right hbp]
        exact hpos (rperm r) (permBits n cperm v) (permBits_lt cperm v) (by rwa [popcnt_permBits])
    · intro u v hu_lt hv_lt ⟨j, hdiff, hsame⟩
      let cfMask := (List.range n).foldr (fun t acc => if cf.testBit t then (1 <<< t) ||| acc else acc) 0
      let u1 := permBits n cperm u ^^^ cfMask
      let v1 := permBits n cperm v ^^^ cfMask
      have hcf_bit : ∀ t : ℕ, t < n → cfMask.testBit t = cf.testBit t := fun t ht => by
        dsimp only [cfMask]
        rw [testBit_foldr_mask (List.range n) (fun k => cf.testBit k) t]
        simp [List.mem_range, ht]
      have hcf_lt : cfMask < 2 ^ n :=
        foldr_mask_lt (List.range n) (fun t => cf.testBit t) (fun _ h => List.mem_range.mp h)
      have hu1_lt : u1 < 2 ^ n := Nat.xor_lt_two_pow (permBits_lt cperm u) hcf_lt
      have hv1_lt : v1 < 2 ^ n := Nat.xor_lt_two_pow (permBits_lt cperm v) hcf_lt
      have hedge1 : ∃ j' : Fin n, u1.testBit j'.val ≠ v1.testBit j'.val ∧
          ∀ i : Fin n, i ≠ j' → u1.testBit i.val = v1.testBit i.val := by
        refine ⟨cperm j, ?_, ?_⟩
        · simp only [u1, v1, Nat.testBit_xor, permBits_testBit, Equiv.symm_apply_apply,
            hcf_bit _ (cperm j).isLt]
          intro he
          apply hdiff
          cases u.testBit j.val <;> cases v.testBit j.val <;> cases cf.testBit (cperm j).val <;> simp_all
        · intro i hi
          simp only [u1, v1, Nat.testBit_xor, permBits_testBit, hcf_bit _ i.isLt]
          have hne : cperm.symm i ≠ j := fun he => hi (by rw [← he, Equiv.apply_symm_apply])
          rw [hsame (cperm.symm i) hne]
      obtain ⟨p, hp⟩ := hcov u1 v1 hu1_lt hv1_lt hedge1
      let r := rperm.symm p
      have hrp_eq : rperm r = p := Equiv.apply_symm_apply rperm p
      refine ⟨r, ?_⟩
      rw [heval_c', heval_c', hrp_eq]
      have hbit_eq : ∀ (x : ℕ) (t : Fin n),
          (permBits n cperm (x ^^^ o' r)).testBit t.val =
            xor (((permBits n cperm x ^^^ cfMask) ^^^ o p).testBit t.val) (base.testBit p.val) := by
        intro x t
        rw [permBits_testBit, Nat.testBit_xor, ho'_bit r (cperm.symm t), hrp_eq, Equiv.apply_symm_apply]
        rw [Nat.testBit_xor, Nat.testBit_xor, permBits_testBit, hcf_bit _ t.isLt]
        cases x.testBit (cperm.symm t).val <;> cases (o p).testBit t.val <;>
          cases cf.testBit t.val <;> cases base.testBit p.val <;> rfl
      by_cases hbp : base.testBit p.val = true
      · rw [ite_eq_left hbp, ite_eq_left hbp]
        have hcomp_eq : ∀ (x : ℕ),
            permBits n cperm (x ^^^ o' r) ^^^ (2 ^ n - 1) = (permBits n cperm x ^^^ cfMask) ^^^ o p := by
          intro x
          apply Nat.eq_of_testBit_eq; intro t
          by_cases ht : t < n
          · rw [Nat.testBit_xor, hbit_eq x ⟨t, ht⟩, hbp, Nat.testBit_two_pow_sub_one]
            simp only [ht, decide_true]
            cases ((permBits n cperm x ^^^ cfMask) ^^^ o p).testBit t <;> rfl
          · have hlt1 : permBits n cperm (x ^^^ o' r) ^^^ (2 ^ n - 1) < 2 ^ n :=
              hcomp_lt _ (permBits_lt cperm _)
            have hlt2 : (permBits n cperm x ^^^ cfMask) ^^^ o p < 2 ^ n :=
              Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (permBits_lt cperm x) hcf_lt) (ho_lt p)
            have hge : n ≤ t := Nat.le_of_not_lt ht
            rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by omega) hge)),
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by omega) hge))]
        rw [hcomp_eq u, hcomp_eq v]
        linarith
      · have hbpf : base.testBit p.val = false := Bool.eq_false_iff.mpr hbp
        rw [ite_eq_right hbp, ite_eq_right hbp]
        have heq_id : ∀ (x : ℕ),
            permBits n cperm (x ^^^ o' r) = (permBits n cperm x ^^^ cfMask) ^^^ o p := by
          intro x
          apply Nat.eq_of_testBit_eq; intro t
          by_cases ht : t < n
          · rw [hbit_eq x ⟨t, ht⟩, hbpf]; simp
          · have hlt1 : permBits n cperm (x ^^^ o' r) < 2 ^ n := permBits_lt cperm _
            have hlt2 : (permBits n cperm x ^^^ cfMask) ^^^ o p < 2 ^ n :=
              Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (permBits_lt cperm x) hcf_lt) (ho_lt p)
            have hge : n ≤ t := Nat.le_of_not_lt ht
            rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by omega) hge)),
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by omega) hge))]
        rw [heq_id u, heq_id v]
        exact hp
  · intro idx hidx r
    have hidx_n : idx < n := lt_of_lt_of_le hidx hd
    rw [ho'_bit r ⟨idx, hidx_n⟩]
    unfold applySymCols
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx]
    dsimp only [Option.map_some, Option.getD_some]
    rw [testBit_foldr_mask (List.range m) _ r.val]
    have hrmem : r.val ∈ List.range m := List.mem_range.mpr r.isLt
    rw [decide_eq_true hrmem, Bool.true_and]
    have hjp : colPerm.getD idx 0 = (cperm ⟨idx, hidx_n⟩).val := by
      change colPerm.getD idx 0 = (cpermFun ⟨idx, hidx_n⟩).val
      dsimp only [cpermFun]; rw [dite_eq_left hidx]
      exact (hcpermD ⟨idx, hidx⟩).symm
    have hjp_lt : (cperm ⟨idx, hidx_n⟩).val < d := by
      change (cpermFun ⟨idx, hidx_n⟩).val < d
      dsimp only [cpermFun]; rw [dite_eq_left hidx]
      exact (cpermD ⟨idx, hidx⟩).isLt
    have hrp_eq : rowPerm.getD r.val 0 = (rperm r).val := (hrperm r).symm
    rw [hjp, hrp_eq]
    have hcol_bit :
        (((List.range d).map fun j =>
          (List.range m).foldr (fun p acc =>
            if hpm : p < m then
              if (o ⟨p, hpm⟩).testBit j then (1 <<< p) ||| acc else acc
            else acc) 0).getD (cperm ⟨idx, hidx_n⟩).val 0).testBit (rperm r).val =
        (o (rperm r)).testBit (cperm ⟨idx, hidx_n⟩).val := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hjp_lt]
      dsimp only [Option.map_some, Option.getD_some]
      rw [testBit_foldr_mask_dite (List.range m)
        (fun p hpm => (o ⟨p, hpm⟩).testBit (cperm ⟨idx, hidx_n⟩).val) (rperm r)]
      simp [List.mem_range, (rperm r).isLt]
    have hcf_bit_r : (((1 <<< m) - 1)).testBit (rperm r).val = true := by
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]; simp [(rperm r).isLt]
    by_cases hcf : cf.testBit (cperm ⟨idx, hidx_n⟩).val = true
    · rw [ite_eq_left hcf, Nat.testBit_xor, Nat.testBit_xor, hcol_bit, hcf_bit_r]
      simp only [hcf, Bool.xor_true]
    · have hcff : cf.testBit (cperm ⟨idx, hidx_n⟩).val = false := Bool.eq_false_iff.mpr hcf
      rw [ite_eq_right (by simp [hcff]), Nat.testBit_xor, hcol_bit]
      simp only [hcff, Bool.xor_false]

/-- If `cols` matches `rows` (transpose of `m × n` bit matrix) and `checkMatrix` accepts `rows`,
then the full column prefix `cols` is excluded. -/
theorem prefixExcluded_of_checkMatrix {n m k : ℕ} {cols rows ops : List ℕ}
    (hmatch : checkColsMatchRows n m cols rows = true)
    (hchk : checkMatrix n m k rows ops = true) :
    PrefixExcluded n m k cols := by
  intro o hagree hv
  unfold checkColsMatchRows at hmatch
  have h123 := ((Bool.and_eq_true _ _).mp hmatch).1
  have h12 := ((Bool.and_eq_true _ _).mp h123).1
  have hrows_lt_all := ((Bool.and_eq_true _ _).mp h123).2
  have hcols_len : cols.length = n := by
    have := ((Bool.and_eq_true _ _).mp h12).1; simpa using this
  have hrows_len : rows.length = m := by
    have := ((Bool.and_eq_true _ _).mp h12).2; simpa using this
  have hall := ((Bool.and_eq_true _ _).mp hmatch).2
  have hrows_eq : ∀ p : Fin m, rows.getD p.val 0 = o p := by
    intro p
    apply Nat.eq_of_testBit_eq; intro j
    by_cases hj : j < n
    · have hj_all := List.all_eq_true.mp hall j (List.mem_range.mpr hj)
      have hp_eq := List.all_eq_true.mp hj_all p.val (List.mem_range.mpr p.isLt)
      have htb : (rows.getD p.val 0).testBit j = (cols.getD j 0).testBit p.val := by
        simpa using hp_eq
      rw [htb, ← hagree j (by omega) p]
    · have hge : n ≤ j := Nat.le_of_not_lt hj
      have ho_lt := hv.1 p
      have hmem : rows.getD p.val 0 ∈ rows := by
        have hp_lt : p.val < rows.length := by omega
        simp [List.getD_eq_getElem?_getD, hp_lt, List.getElem_mem hp_lt]
      have hr_lt : rows.getD p.val 0 < 2 ^ n :=
        of_decide_eq_true (List.all_eq_true.mp hrows_lt_all _ hmem)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hr_lt (Nat.pow_le_pow_right (by omega) hge)),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le ho_lt (Nat.pow_le_pow_right (by omega) hge))]
  exact checkMatrix_sound hchk hrows_eq hv

/-- Direct point-wise backward-induction step avoiding a monolithic witness list. -/
theorem prefixExcluded_of_pointwise_trans {n m k d : ℕ} (hm : 1 ≤ m) (hd : d + 1 ≤ n) (hkn : k ≤ n)
    {src dst : List (List ℕ)}
    (hsrc_len : ∀ pref ∈ src, pref.length = d)
    (hdst_excl : ∀ pref ∈ dst, PrefixExcluded n m k pref)
    (hstep : ∀ t : ℕ, t < src.length * (1 <<< (m - 1)) →
      let half := 1 <<< (m - 1)
      ∃ (canIdx : ℕ) (rp : List ℕ) (base : ℕ) (cp : List ℕ) (cf : ℕ),
        checkOneTrans m d dst (src.getD (t / half) []) (t % half) canIdx rp base cp cf = true) :
    ∀ si : ℕ, si < src.length → PrefixExcluded n m k (src.getD si []) := by
  intro si hsi o hagree hv
  have hpref_len : (src.getD si []).length = d :=
    hsrc_len _ (by simp [List.getD_eq_getElem?_getD, hsi, List.getElem_mem hsi])
  let rawC := (List.range m).foldr (fun p acc =>
    if hpm : p < m then if (o ⟨p, hpm⟩).testBit d then (1 <<< p) ||| acc else acc else acc) 0
  have hrawC_lt : rawC < 2 ^ m :=
    foldr_mask_dite_lt (List.range m) (fun p hpm => (o ⟨p, hpm⟩).testBit d)
      (fun _ h => List.mem_range.mp h)
  let flipD := rawC.testBit (m - 1)
  let c := if flipD then rawC ^^^ ((1 <<< m) - 1) else rawC
  set half := 1 <<< (m - 1)
  have hhalf_eq : half = 2 ^ (m - 1) := by simp [half, Nat.shiftLeft_eq]
  have hc_lt : c < half := by
    rw [hhalf_eq]
    by_cases hf : flipD = true
    · simp only [c, hf, ↓reduceIte]
      have htop : (rawC ^^^ ((1 <<< m) - 1)).testBit (m - 1) = false := by
        rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
        simp only [show m - 1 < m by omega, decide_true, Bool.xor_true]
        change (!flipD) = false
        simp [hf]
      have hlt_m : rawC ^^^ ((1 <<< m) - 1) < 2 ^ m :=
        Nat.xor_lt_two_pow hrawC_lt (by rw [Nat.shiftLeft_eq, one_mul]; omega)
      exact lt_two_pow_of_testBit_false fun t ht => by
        by_cases htm : t = m - 1
        · subst htm; exact htop
        · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt_m (Nat.pow_le_pow_right (by omega) (by omega)))
    · have hff : flipD = false := Bool.eq_false_iff.mpr hf
      simp only [c, hff, Bool.false_eq_true, ↓reduceIte]
      exact lt_two_pow_of_testBit_false fun t ht => by
        by_cases htm : t = m - 1
        · subst htm; exact hff
        · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hrawC_lt (Nat.pow_le_pow_right (by omega) (by omega)))
  have hcol_extract : ∀ (f : Fin m → ℕ) (j : ℕ) (p : Fin m),
      ((List.range m).foldr (fun q acc =>
        if hqm : q < m then if (f ⟨q, hqm⟩).testBit j then (1 <<< q) ||| acc else acc else acc) 0).testBit p.val =
      (f p).testBit j := by
    intro f j p
    rw [testBit_foldr_mask_dite (List.range m) (fun q hqm => (f ⟨q, hqm⟩).testBit j) p]
    simp [List.mem_range, p.isLt]
  have h_exists_o1 : ∃ o1 : Fin m → ℕ, ValidLayerSystem n m k o1 ∧
      (∀ j : ℕ, j < d → ∀ p : Fin m, (o1 p).testBit j = (o p).testBit j) ∧
      (∀ p : Fin m, (o1 p).testBit d = c.testBit p.val) := by
    by_cases hf : flipD = true
    · let idL := List.range m
      let idC := List.range (d + 1)
      have hpermM : isPerm m idL = true := by unfold isPerm; simp [idL]
      have hpermD : isPerm (d + 1) idC = true := by unfold isPerm; simp [idC]
      obtain ⟨o', hv', hbit'⟩ := validLayerSystem_sym hd hkn hpermM hpermD (base := 0) (cf := 1 <<< d) hv
      have hget_col : ∀ (j : ℕ) (hj : j < d + 1) (p : Fin m),
          (((List.range (d + 1)).map fun jj =>
            (List.range m).foldr (fun q acc =>
              if hqm : q < m then if (o ⟨q, hqm⟩).testBit jj then (1 <<< q) ||| acc else acc else acc) 0).getD
            j 0).testBit p.val = (o p).testBit j := fun j hj p => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
        dsimp only [Option.map_some, Option.getD_some]
        exact hcol_extract o j p
      refine ⟨o', hv', ?_, ?_⟩
      · intro j hj p
        have hjd1 : j < d + 1 := by omega
        rw [hbit' j hjd1 p]
        unfold applySymCols
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hjd1]
        dsimp only [Option.map_some, Option.getD_some]
        rw [testBit_foldr_mask (List.range m) _ p.val]
        have hpmem : p.val ∈ List.range m := List.mem_range.mpr p.isLt
        rw [decide_eq_true hpmem, Bool.true_and]
        have hidC_j : idC.getD j 0 = j := by simp [idC, List.getD_eq_getElem?_getD, hjd1]
        have hidL_p : idL.getD p.val 0 = p.val := by simp [idL, List.getD_eq_getElem?_getD, p.isLt]
        rw [hidC_j, hidL_p]
        have hcf_j : (1 <<< d).testBit j = false := by
          rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]; simp [show d ≠ j by omega]
        rw [ite_eq_right (by simp [hcf_j]), Nat.xor_zero]
        exact hget_col j hjd1 p
      · intro p
        have hdd1 : d < d + 1 := by omega
        rw [hbit' d hdd1 p]
        unfold applySymCols
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hdd1]
        dsimp only [Option.map_some, Option.getD_some]
        rw [testBit_foldr_mask (List.range m) _ p.val]
        have hpmem : p.val ∈ List.range m := List.mem_range.mpr p.isLt
        rw [decide_eq_true hpmem, Bool.true_and]
        have hidC_d : idC.getD d 0 = d := by simp [idC, List.getD_eq_getElem?_getD, hdd1]
        have hidL_p : idL.getD p.val 0 = p.val := by simp [idL, List.getD_eq_getElem?_getD, p.isLt]
        rw [hidC_d, hidL_p]
        have hcf_d : (1 <<< d).testBit d = true := by
          rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]; simp
        rw [ite_eq_left hcf_d, Nat.xor_zero, Nat.testBit_xor, hget_col d hdd1 p]
        have hraw_p : rawC.testBit p.val = (o p).testBit d := hcol_extract o d p
        simp only [c, hf, ↓reduceIte, Nat.testBit_xor, hraw_p]
    · refine ⟨o, hv, fun _ _ _ => rfl, fun p => ?_⟩
      simp only [c, hf, Bool.false_eq_true, ↓reduceIte]
      exact (hcol_extract o d p).symm
  obtain ⟨o1, hv1, ho1_pref, ho1_d⟩ := h_exists_o1
  have ht_lt : si * half + c < src.length * half := by
    calc si * half + c < si * half + half := Nat.add_lt_add_left hc_lt _
      _ = (si + 1) * half := by ring
      _ ≤ src.length * half := Nat.mul_le_mul_right _ hsi
  have hhalf_pos : 0 < half := by rw [hhalf_eq]; exact Nat.pow_pos (by omega)
  have hdiv_eq : (si * half + c) / half = si := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hhalf_pos, Nat.div_eq_of_lt hc_lt, zero_add]
  have hmod_eq : (si * half + c) % half = c := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc_lt]
  obtain ⟨canIdx, rp, base, cp, cf, h1trans⟩ := hstep (si * half + c) ht_lt
  rw [hdiv_eq, hmod_eq] at h1trans
  unfold checkOneTrans at h1trans
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1trans
  obtain ⟨⟨⟨⟨hrp, hcp⟩, _hbase⟩, hcan_lt⟩, happly⟩ := h1trans
  obtain ⟨o2, hv2, hbit2⟩ := validLayerSystem_sym hd hkn hrp hcp (base := base) (cf := cf) hv1
  have hdst_mem : dst.getD canIdx [] ∈ dst := by
    simp [List.getD_eq_getElem?_getD, hcan_lt, List.getElem_mem hcan_lt]
  refine hdst_excl (dst.getD canIdx []) hdst_mem o2 ?_ hv2
  intro idx hidx_dst r
  have hdst_len : (dst.getD canIdx []).length = d + 1 := by
    rw [← happly]; unfold applySymCols; simp
  have hidx_d1 : idx < d + 1 := by omega
  rw [hbit2 idx hidx_d1 r, ← happly]
  unfold applySymCols
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx_d1]
  dsimp only [Option.map_some, Option.getD_some]
  rw [testBit_foldr_mask (List.range m) _ r.val]
  have hrmem : r.val ∈ List.range m := List.mem_range.mpr r.isLt
  rw [decide_eq_true hrmem, Bool.true_and]
  rw [show ((List.range (d + 1)).map _).getD idx 0 = _ from by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx_d1]]
  dsimp only [Option.map_some, Option.getD_some]
  rw [testBit_foldr_mask (List.range m) _ r.val]
  simp only [decide_eq_true hrmem, Bool.true_and]
  obtain ⟨cperm, hcperm⟩ := isPerm_equiv hcp
  obtain ⟨rperm, hrperm⟩ := isPerm_equiv hrp
  have hjp_lt : cp.getD idx 0 < d + 1 := by
    rw [← hcperm ⟨idx, hidx_d1⟩]; exact (cperm ⟨idx, hidx_d1⟩).isLt
  have hrp_lt : rp.getD r.val 0 < m := by
    rw [← hrperm r]; exact (rperm r).isLt
  have hcol_bit_eq :
      (((List.range (d + 1)).map fun j =>
        (List.range m).foldr (fun p acc =>
          if hpm : p < m then if (o1 ⟨p, hpm⟩).testBit j then (1 <<< p) ||| acc else acc else acc) 0).getD
        (cp.getD idx 0) 0).testBit (rp.getD r.val 0) =
      ((src.getD si [] ++ [c]).getD (cp.getD idx 0) 0).testBit (rp.getD r.val 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hjp_lt]
    dsimp only [Option.map_some, Option.getD_some]
    rw [hcol_extract o1 (cp.getD idx 0) ⟨rp.getD r.val 0, hrp_lt⟩]
    by_cases hjd : cp.getD idx 0 < d
    · have hlt_len : cp.getD idx 0 < (src.getD si []).length := by omega
      have h1 := ho1_pref (cp.getD idx 0) hjd ⟨rp.getD r.val 0, hrp_lt⟩
      have h2 := hagree (cp.getD idx 0) hlt_len ⟨rp.getD r.val 0, hrp_lt⟩
      have h3 : (src.getD si []).getD (cp.getD idx 0) 0 =
          (src.getD si [] ++ [c]).getD (cp.getD idx 0) 0 := by
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by simpa [List.getD_eq_getElem?_getD] using hlt_len)]
      rw [h1, h2, h3]
    · have hjeq : cp.getD idx 0 = d := by omega
      have h1 := ho1_d ⟨rp.getD r.val 0, hrp_lt⟩
      have h3 : c = (src.getD si [] ++ [c]).getD d 0 := by
        have hlen' : (src[si]?.getD []).length = d := by
          simpa [List.getD_eq_getElem?_getD] using hpref_len
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by omega : (src[si]?.getD []).length ≤ d), hlen']
        simp
      rw [hjeq, h1]
      exact congrArg (fun x => x.testBit (rp.getD r.val 0)) h3
  split_ifs <;> simp only [Nat.testBit_xor, hcol_bit_eq]

/-- Helper turning a `checkTransSub` certificate into the pointwise hypothesis. -/
theorem checkTransSub_pointwise {m d : ℕ} {src dst : List (List ℕ)} {lo : ℕ}
    {slice : List (ℕ × ℕ × ℕ × List ℕ × ℕ × List ℕ × ℕ)}
    (hok : checkTransSub m d src dst lo slice = true) :
    ∀ t : ℕ, lo ≤ t → t < lo + slice.length →
      let half := 1 <<< (m - 1)
      ∃ (canIdx : ℕ) (rp : List ℕ) (base : ℕ) (cp : List ℕ) (cf : ℕ),
        checkOneTrans m d dst (src.getD (t / half) []) (t % half) canIdx rp base cp cf = true := by
  intro t hlo hhi
  unfold checkTransSub at hok
  have hoff : t - lo < slice.length := by omega
  have h := List.all_eq_true.mp hok (t - lo) (List.mem_range.mpr hoff)
  have ht_eq : lo + (t - lo) = t := by omega
  rw [ht_eq] at h
  rcases hwt : slice.getD (t - lo) (0, 0, 0, [], 0, [], 0) with ⟨si', c', canIdx, rp, base, cp, cf⟩
  rw [hwt] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨_hsi, _hc⟩, hchk⟩ := h
  exact ⟨canIdx, rp, base, cp, cf, hchk⟩

end Hypercube110a
