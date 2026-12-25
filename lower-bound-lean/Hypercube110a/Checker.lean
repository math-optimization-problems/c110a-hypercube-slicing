module
/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file ../LICENSE.
-/

public import Hypercube110a.FaceAndRules

/-!
# Flat Stack-Based Refutation Checker (Zero Custom `inductive` Types)

Every opcode is packed into a single `Nat`:
- `kind = code &&& 3`:
  - `0`: `BOOM p`: checks `((pos[p] &&& neg[p]) &&& ((1 <<< (2^n)) - 1)) ≠ 0`, pops top state.
  - `1`: `INC p`: runs `n` bit-parallel inclusion passes on row `p`.
  - `2`: `CMP p i j a`: checks `p < m`, `i < n`, `j < n`, `i ≠ j`, `a < 2^n`,
       `a &&& ((1<<<i) ||| (1<<<j)) = 0`, `pos[p].testBit (a ||| (1<<<j))`,
       `neg[p].testBit (a ||| (1<<<i))`, then pushes `w_i < w_j` consequences on row `p`.
  - `3`: `SPLIT u i`: checks `i < n`, `u < 2^n`, `!(u.testBit i)`, pops top state and pushes
       `m` branches imposing `neg[p] |= 1 <<< lo` and `pos[p] |= 1 <<< hi`.

Accepts iff the final stack is empty.
-/

@[expose] public section

namespace Hypercube110a

/-- Valid oriented `(n, m, k)` cover with explicit layer bounds. -/
def ValidLayerSystem (n m k : ℕ) (o : Fin m → ℕ) : Prop :=
  (∀ p, o p < 2 ^ n) ∧
  ∃ (w : Fin m → Fin n → ℝ) (c : Fin m → ℝ),
    (∀ p i, 0 ≤ w p i) ∧
    (∀ p v, v < 2 ^ n → popcnt n v ≤ n - k → evalPos n (w p) (c p) v < 0) ∧
    (∀ p v, v < 2 ^ n → k ≤ popcnt n v → 0 < evalPos n (w p) (c p) v) ∧
    (∀ u v, u < 2 ^ n → v < 2 ^ n →
      (∃ j : Fin n, u.testBit j.val ≠ v.testBit j.val ∧
        ∀ i : Fin n, i ≠ j → u.testBit i.val = v.testBit i.val) →
      ∃ p : Fin m, evalPos n (w p) (c p) (u ^^^ o p) * evalPos n (w p) (c p) (v ^^^ o p) < 0)

/-- Bridge from `CoversCube` + `¬ CoversCube k (m - 1)` to `ValidLayerSystem`. -/
theorem CoversCube.toValidLayerSystem {n m k : ℕ}
    (hm : 1 ≤ m) (hkn : k ≤ n) (hno : ¬ CoversCube k (m - 1)) (h : CoversCube n m) :
    ∃ o : Fin m → ℕ, ValidLayerSystem n m k o := by
  obtain ⟨o, ho_lt, w, c, hw, hcov⟩ := h.toOriented
  exact ⟨o, ho_lt, w, c, hw,
    fun p v hv_lt hv => OrientedCover.neg_of_popcnt_le ho_lt hm hkn hno w c hw hcov p hv_lt hv,
    fun p v hv_lt hv => OrientedCover.pos_of_popcnt_ge ho_lt hm hkn hno w c hw hcov p hv_lt hv,
    hcov⟩

/-- Bitmask of all `v < 2^n` with bit `i` equal to `0`. -/
def lowMask (n i : ℕ) : ℕ :=
  (List.range (2 ^ n)).foldr (fun v acc => if v.testBit i then acc else (1 <<< v) ||| acc) 0

/-- Single-bit inclusion step for coordinate `i` (shift by `2^i`). -/
def incBit (lows : List ℕ) (pn : ℕ × ℕ) (i : ℕ) : ℕ × ℕ :=
  let li := lows.getD i 0
  let s := 1 <<< i
  (pn.1 ||| ((pn.1 &&& li) <<< s), pn.2 ||| ((pn.2 &&& (li <<< s)) >>> s))

/-- One full sweep over coordinates `0..n-1`. -/
def incSweep (n : ℕ) (lows : List ℕ) (pn : ℕ × ℕ) : ℕ × ℕ :=
  (List.range n).foldl (incBit lows) pn

/-- Repeat `incSweep` `n` times (saturates inclusion on `Q_n`). -/
def incSat (n : ℕ) (lows : List ℕ) (pn : ℕ × ℕ) : ℕ × ℕ :=
  (List.range n).foldl (fun acc _ => incSweep n lows acc) pn

/-- Update element `idx` of a list. -/
def listSet {α : Type} (xs : List α) (idx : ℕ) (val : α) : List α :=
  match xs, idx with
  | [], _ => []
  | _ :: rest, 0 => val :: rest
  | x :: rest, k + 1 => x :: listSet rest k val

/-- Check and apply one packed bytecode instruction to the active state stack. -/
def stepOp (n m : ℕ) (rows lows : List ℕ) (vMask : ℕ) (stk : List (List (ℕ × ℕ))) (code : ℕ) :
    Option (List (List (ℕ × ℕ))) :=
  match stk with
  | [] => none
  | st :: rest =>
    let kind := code &&& 3
    if kind == 0 then
      let p := (code >>> 2) &&& 7
      if p < m then
        let pn := st.getD p (0, 0)
        if ((pn.1 &&& pn.2) &&& vMask) != 0 then some rest else none
      else none
    else if kind == 1 then
      let p := (code >>> 2) &&& 7
      if p < m then
        let pn := incSat n lows (st.getD p (0, 0))
        some (listSet st p pn :: rest)
      else none
    else if kind == 2 then
      let p := (code >>> 2) &&& 7
      let i := (code >>> 5) &&& 7
      let j := (code >>> 8) &&& 7
      let a := code >>> 11
      if p < m && i < n && j < n && i != j && a < 2 ^ n then
        let si := 1 <<< i
        let sj := 1 <<< j
        if (a &&& (si ||| sj)) == 0 then
          let pn := st.getD p (0, 0)
          if pn.1.testBit (a ||| sj) && pn.2.testBit (a ||| si) then
            let bij := (lows.getD i 0) &&& (lows.getD j 0)
            let np := pn.1 ||| (((pn.1 >>> si) &&& bij) <<< sj)
            let nn := pn.2 ||| (((pn.2 >>> sj) &&& bij) <<< si)
            some (listSet st p (np, nn) :: rest)
          else none
        else none
      else none
    else
      let i := (code >>> 2) &&& 7
      let u := code >>> 5
      if i < n && u < 2 ^ n && !u.testBit i then
        let v := u ||| (1 <<< i)
        let branches := (List.range m).map fun p =>
          let r := rows.getD p 0
          let ou := u ^^^ r
          let ov := v ^^^ r
          let lo := if ou < ov then ou else ov
          let hi := if ou < ov then ov else ou
          let pn := st.getD p (0, 0)
          listSet st p (pn.1 ||| (1 <<< hi), pn.2 ||| (1 <<< lo))
        some (branches ++ rest)
      else none

/-- Fast `Nat` popcount over bits `0..n-1`. -/
def popcntNat (n v : ℕ) : ℕ :=
  (List.range n).countP (fun i => v.testBit i)

/-- Initial `(pos, neg)` bitmask pair from layer bounds `|v| ≤ n-k ⇒ neg`, `|v| ≥ k ⇒ pos`. -/
def initPair (n k : ℕ) : ℕ × ℕ :=
  let V := 2 ^ n
  let pp := (List.range V).foldr (fun v acc => if k ≤ popcntNat n v then (1 <<< v) ||| acc else acc) 0
  let nn := (List.range V).foldr (fun v acc => if popcntNat n v ≤ n - k then (1 <<< v) ||| acc else acc) 0
  (pp, nn)

/-- Execute a flat opcode list on a stack, returning `true` iff no error and final stack is empty. -/
def runOps (n m : ℕ) (rows lows : List ℕ) (vMask : ℕ) : List (List (ℕ × ℕ)) → List ℕ → Bool
  | [], [] => true
  | _ :: _, [] => false
  | stk, code :: rest =>
    match stepOp n m rows lows vMask stk code with
    | none => false
    | some stk' => runOps n m rows lows vMask stk' rest

/-- Top-level ground check using precomputed `lows`, `vMask`, and `initP` (avoids recomputing
`lowMask` and `initPair` for every matrix). -/
def checkMatrixWith (n m : ℕ) (lows : List ℕ) (vMask : ℕ) (initP : ℕ × ℕ)
    (rows ops : List ℕ) : Bool :=
  rows.length == m && runOps n m rows lows vMask [List.replicate m initP] ops

/-- Top-level ground check for one complete `m × n` orientation matrix. -/
def checkMatrix (n m k : ℕ) (rows ops : List ℕ) : Bool :=
  let lows := (List.range n).map (lowMask n)
  let vMask := (1 <<< (2 ^ n)) - 1
  let init := (List.range m).map (fun _ => initPair n k)
  rows.length == m && runOps n m rows lows vMask [init] ops

theorem checkMatrixWith_eq (n m k : ℕ) {lows : List ℕ} {vMask : ℕ} {initP : ℕ × ℕ}
    (hlows : lows = (List.range n).map (lowMask n))
    (hmask : vMask = (1 <<< (2 ^ n)) - 1)
    (hinit : initP = initPair n k)
    (rows ops : List ℕ) :
    checkMatrixWith n m lows vMask initP rows ops = checkMatrix n m k rows ops := by
  subst hlows; subst hmask; subst hinit
  unfold checkMatrixWith checkMatrix
  have hrep : List.replicate m (initPair n k) = (List.range m).map (fun _ => initPair n k) := by
    apply List.ext_getElem (by simp)
    intro i _ _; simp
  rw [hrep]

/-! ### Soundness Theorems -/

private theorem nat_or_eq_add {a b : ℕ} (h : a &&& b = 0) : a ||| b = a + b := by
  have hx : a ^^^ b = a + b := by
    induction a using Nat.strongRecOn generalizing b with
    | ind a ih =>
      by_cases ha : a = 0
      · subst ha; simp
      · by_cases hb : b = 0
        · subst hb; simp
        · have hd : (a / 2) &&& (b / 2) = 0 := by
            apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.testBit_and, ← Nat.testBit_succ, ← Nat.testBit_succ,
              ← Nat.testBit_and, h, Nat.zero_testBit, Nat.zero_testBit]
          have hrec := ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by omega)) hd
          apply Nat.eq_of_testBit_eq; intro k
          cases k with
          | zero =>
            have h0 : (a &&& b).testBit 0 = false := by rw [h]; exact Nat.zero_testBit 0
            rw [Nat.testBit_and] at h0
            rw [Nat.testBit_xor]
            have ha0 := Nat.mod_two_eq_zero_or_one a
            have hb0 := Nat.mod_two_eq_zero_or_one b
            rcases ha0 with ha0 | ha0 <;> rcases hb0 with hb0 | hb0 <;>
              simp [Nat.testBit_zero, ha0, hb0] at h0 ⊢ <;> omega
          | succ k =>
            have hxor_div : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
              apply Nat.eq_of_testBit_eq; intro r
              rw [Nat.testBit_xor, ← Nat.testBit_succ, Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ]
            have hadd_div : (a + b) / 2 = (a / 2) + (b / 2) := by
              have h0 : (a &&& b).testBit 0 = false := by rw [h]; exact Nat.zero_testBit 0
              rw [Nat.testBit_and] at h0
              have ha0 := Nat.mod_two_eq_zero_or_one a
              have hb0 := Nat.mod_two_eq_zero_or_one b
              rcases ha0 with ha0 | ha0 <;> rcases hb0 with hb0 | hb0 <;>
                simp [Nat.testBit_zero, ha0, hb0] at h0
              all_goals omega
            have := congrArg (fun t => t.testBit k) hrec
            simpa [Nat.testBit_succ, hxor_div, hadd_div] using this
  have hxo : a ||| b = a ^^^ b := by
    apply Nat.eq_of_testBit_eq; intro k
    have hk := congrArg (fun t => t.testBit k) h
    simp only [Nat.testBit_and, Nat.zero_testBit] at hk
    simp only [Nat.testBit_or, Nat.testBit_xor]
    cases ha : a.testBit k <;> cases hb : b.testBit k <;> simp_all
  exact hxo.trans hx

private theorem popcntNat_eq {n v : ℕ} : popcntNat n v = popcnt n v := by
  unfold popcntNat popcnt
  rw [List.countP_eq_length_filter]
  have hnodup : ((List.range n).filter (fun i => v.testBit i)).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij (fun i hi => ⟨i, List.mem_range.mp ((List.mem_filter.mp (List.mem_toFinset.mp hi)).1)⟩)
    ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
  · intro i₁ _ i₂ _ h; exact congrArg Fin.val h
  · intro i hi
    refine ⟨i.val, ?_, rfl⟩
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨List.mem_range.mpr i.isLt, (Finset.mem_filter.mp hi).2⟩

private theorem testBit_lowMask {n i v : ℕ} (hv : v < 2 ^ n) :
    (lowMask n i).testBit v = !v.testBit i := by
  unfold lowMask
  have hgen : ∀ (l : List ℕ),
      (l.foldr (fun (x : ℕ) acc => if Nat.testBit x i then acc else (1 <<< x) ||| acc) 0).testBit v =
        decide (v ∈ l ∧ Nat.testBit v i = false) := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldr_cons, List.mem_cons]
      by_cases hx : x.testBit i = true
      · simp only [hx, ↓reduceIte, ih]
        by_cases hxv : x = v
        · subst hxv; simp [hx]
        · simp [Ne.symm hxv]
      · have hxf : x.testBit i = false := Bool.eq_false_iff.mpr hx
        simp only [hxf, Bool.false_eq_true, ↓reduceIte, Nat.testBit_or, ih]
        rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
        by_cases hxv : x = v
        · subst hxv; simp [hxf]
        · simp [hxv, Ne.symm hxv]
  rw [hgen]
  simp only [List.mem_range, hv, true_and]
  cases v.testBit i <;> simp

/-- A sign pair `(pp, nn)` is sound for `(w, c)` if every set bit `< 2^n` has the asserted strict sign. -/
def PairSound (n : ℕ) (w : Fin n → ℝ) (c : ℝ) (pn : ℕ × ℕ) : Prop :=
  (∀ v, v < 2 ^ n → pn.1.testBit v = true → 0 < evalPos n w c v) ∧
  (∀ v, v < 2 ^ n → pn.2.testBit v = true → evalPos n w c v < 0)

/-- A state `st` (list of `m` pairs) is sound for `(w, c)`. -/
def StateSound (n m : ℕ) (w : Fin m → Fin n → ℝ) (c : Fin m → ℝ) (st : List (ℕ × ℕ)) : Prop :=
  st.length = m ∧ ∀ p : Fin m, PairSound n (w p) (c p) (st.getD p.val (0, 0))

private theorem listSet_length {α : Type} (xs : List α) (idx : ℕ) (val : α) :
    (listSet xs idx val).length = xs.length := by
  induction xs generalizing idx with
  | nil => simp [listSet]
  | cons x xs ih =>
    cases idx with
    | zero => simp [listSet]
    | succ k => simp [listSet, ih]

private theorem listSet_getD_eq {α : Type} (xs : List α) (idx : ℕ) (val d : α) (h : idx < xs.length) :
    (listSet xs idx val).getD idx d = val := by
  induction xs generalizing idx with
  | nil => simp at h
  | cons x xs ih =>
    cases idx with
    | zero => simp [listSet]
    | succ k =>
      simp only [listSet, List.getD_cons_succ]
      exact ih k (by simpa using h)

private theorem listSet_getD_ne {α : Type} (xs : List α) (idx j : ℕ) (val d : α) (hne : j ≠ idx) :
    (listSet xs idx val).getD j d = xs.getD j d := by
  induction xs generalizing idx j with
  | nil => simp [listSet]
  | cons x xs ih =>
    cases idx with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' => simp [listSet]
    | succ k =>
      cases j with
      | zero => simp [listSet]
      | succ j' =>
        simp only [listSet, List.getD_cons_succ]
        exact ih k j' (fun he => hne (congrArg Nat.succ he))

private theorem pairSound_incBit {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (c : ℝ)
    {pn : ℕ × ℕ} (hs : PairSound n w c pn) (i : ℕ) :
    PairSound n w c (incBit ((List.range n).map (lowMask n)) pn i) := by
  unfold incBit
  by_cases hi : i < n
  · have hlow : ((List.range n).map (lowMask n)).getD i 0 = lowMask n i := by
      simp [List.getD_eq_getElem?_getD, hi]
    rw [hlow]
    set s := 1 <<< i
    have hs_eq : s = 2 ^ i := by simp [s, Nat.shiftLeft_eq]
    constructor
    · intro v hv hbit
      rw [Nat.testBit_or] at hbit
      cases hb1 : pn.1.testBit v with
      | true => exact hs.1 v hv hb1
      | false =>
        simp only [hb1, Bool.false_or] at hbit
        rw [hs_eq, Nat.testBit_shiftLeft] at hbit
        have hge : 2 ^ i ≤ v := by
          cases hd : decide (2 ^ i ≤ v) with
          | false => simp [hd] at hbit
          | true => exact of_decide_eq_true hd
        simp only [hge, decide_true, Bool.true_and, Nat.testBit_and] at hbit
        have h1 : pn.1.testBit (v - 2 ^ i) = true := ((Bool.and_eq_true _ _).mp hbit).1
        have h2 : (lowMask n i).testBit (v - 2 ^ i) = true := ((Bool.and_eq_true _ _).mp hbit).2
        have hsub_lt : v - 2 ^ i < 2 ^ n := lt_of_le_of_lt (Nat.sub_le _ _) hv
        rw [testBit_lowMask hsub_lt] at h2
        have hbit_i : (v - 2 ^ i).testBit i = false := by simpa using h2
        have hdisj : (v - 2 ^ i) &&& 2 ^ i = 0 := by
          apply Nat.eq_of_testBit_eq; intro r
          rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
          by_cases hr : r = i
          · subst hr; simp [hbit_i]
          · simp [Ne.symm hr]
        have hadd : v = (v - 2 ^ i) ||| 2 ^ i := by
          rw [nat_or_eq_add hdisj]; omega
        have hsub_and : (v - 2 ^ i) &&& v = v - 2 ^ i := by
          apply Nat.eq_of_testBit_eq; intro t
          rw [Nat.testBit_and]
          nth_rw 2 [hadd]
          rw [Nat.testBit_or, Nat.testBit_two_pow]
          by_cases ht : t = i
          · subst ht; simp [hbit_i]
          · simp [Ne.symm ht]
        exact lt_of_lt_of_le (hs.1 (v - 2 ^ i) hsub_lt h1) (evalPos_mono hw c hsub_and)
    · intro v hv hbit
      rw [Nat.testBit_or] at hbit
      cases hb1 : pn.2.testBit v with
      | true => exact hs.2 v hv hb1
      | false =>
        simp only [hb1, Bool.false_or] at hbit
        rw [hs_eq, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft] at hbit
        have h1 : pn.2.testBit (2 ^ i + v) = true := ((Bool.and_eq_true _ _).mp hbit).1
        have h2 := ((Bool.and_eq_true _ _).mp hbit).2
        have hge : 2 ^ i ≤ 2 ^ i + v := Nat.le_add_right _ _
        simp only [hge, decide_true, Bool.true_and, Nat.add_sub_cancel_left] at h2
        have hlow_v : v.testBit i = false := by
          rw [testBit_lowMask hv] at h2; simpa using h2
        have hv_add_eq : 2 ^ i + v = v ||| 2 ^ i := by
          rw [Nat.add_comm]; symm
          exact nat_or_eq_add (by
            apply Nat.eq_of_testBit_eq; intro r
            rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
            by_cases hr : r = i
            · subst hr; simp [hlow_v]
            · simp [Ne.symm hr])
        have hadd_lt : 2 ^ i + v < 2 ^ n := by
          rw [hv_add_eq]
          exact Nat.or_lt_two_pow hv (Nat.pow_lt_pow_right (by omega) hi)
        have hsub_and : v &&& (2 ^ i + v) = v := by
          rw [hv_add_eq]
          apply Nat.eq_of_testBit_eq; intro r
          rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow]
          cases v.testBit r <;> simp
        exact lt_of_le_of_lt (evalPos_mono hw c hsub_and) (hs.2 (2 ^ i + v) hadd_lt h1)
  · have hlow : ((List.range n).map (lowMask n)).getD i 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, hi]
    rw [hlow]
    simpa using hs

private theorem pairSound_incSat {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (c : ℝ)
    {pn : ℕ × ℕ} (hs : PairSound n w c pn) :
    PairSound n w c (incSat n ((List.range n).map (lowMask n)) pn) := by
  have hsweep : ∀ q, PairSound n w c q → PairSound n w c (incSweep n ((List.range n).map (lowMask n)) q) := by
    intro q hq
    unfold incSweep
    have hfold : ∀ (l : List ℕ) r, PairSound n w c r → PairSound n w c (l.foldl (incBit ((List.range n).map (lowMask n))) r) := by
      intro l; induction l with
      | nil => exact fun _ hr => hr
      | cons x xs ih => exact fun r hr => ih _ (pairSound_incBit hw c hr x)
    exact hfold _ q hq
  unfold incSat
  have hfold : ∀ (l : List ℕ) r, PairSound n w c r →
      PairSound n w c (l.foldl (fun acc _ => incSweep n ((List.range n).map (lowMask n)) acc) r) := by
    intro l; induction l with
    | nil => exact fun _ hr => hr
    | cons _ xs ih => exact fun r hr => ih _ (hsweep r hr)
  exact hfold _ pn hs

private theorem pairSound_cmp {n : ℕ} {w : Fin n → ℝ} (c : ℝ)
    {pn : ℕ × ℕ} (hs : PairSound n w c pn)
    {i j a : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) (ha : a < 2 ^ n)
    (hadisj : a &&& ((1 <<< i) ||| (1 <<< j)) = 0)
    (hposA : pn.1.testBit (a ||| (1 <<< j)) = true)
    (hnegA : pn.2.testBit (a ||| (1 <<< i)) = true) :
    let bij := ((List.range n).map (lowMask n)).getD i 0 &&& ((List.range n).map (lowMask n)).getD j 0
    PairSound n w c
      (pn.1 ||| (((pn.1 >>> (1 <<< i)) &&& bij) <<< (1 <<< j)),
       pn.2 ||| (((pn.2 >>> (1 <<< j)) &&& bij) <<< (1 <<< i))) := by
  have hli : ((List.range n).map (lowMask n)).getD i 0 = lowMask n i := by
    simp [List.getD_eq_getElem?_getD, hi]
  have hlj : ((List.range n).map (lowMask n)).getD j 0 = lowMask n j := by
    simp [List.getD_eq_getElem?_getD, hj]
  have hAi : a.testBit i = false := by
    have h := congrArg (fun t => t.testBit i) hadisj
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, decide_true, Bool.true_or, Bool.and_true, Nat.zero_testBit] at h
    exact h
  have hAj : a.testBit j = false := by
    have h := congrArg (fun t => t.testBit j) hadisj
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, decide_true, Bool.or_true, Bool.and_true, Nat.zero_testBit] at h
    exact h
  have hlt_ai : a ||| (1 <<< i) < 2 ^ n := by
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.or_lt_two_pow ha (Nat.pow_lt_pow_right (by omega) hi)
  have hlt_aj : a ||| (1 <<< j) < 2 ^ n := by
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.or_lt_two_pow ha (Nat.pow_lt_pow_right (by omega) hj)
  have hw_lt : w ⟨i, hi⟩ < w ⟨j, hj⟩ :=
    evalPos_weight_lt c (fun he => hij (congrArg Fin.val he)) hAi hAj
      (by simpa [Nat.shiftLeft_eq] using hs.2 _ hlt_ai hnegA)
      (by simpa [Nat.shiftLeft_eq] using hs.1 _ hlt_aj hposA)
  dsimp only
  rw [hli, hlj]
  have hadd_or : ∀ (b r : ℕ), b.testBit r = false → 2 ^ r + b = b ||| (1 <<< r) := by
    intro b r hbr
    rw [Nat.add_comm, Nat.shiftLeft_eq, one_mul]; symm
    exact nat_or_eq_add (by
      apply Nat.eq_of_testBit_eq; intro t
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases ht : t = r
      · subst ht; simp [hbr]
      · simp [Ne.symm ht])
  constructor
  · intro v hv hbit
    rw [Nat.testBit_or] at hbit
    cases hb1 : pn.1.testBit v with
    | true => exact hs.1 v hv hb1
    | false =>
      simp only [hb1, Bool.false_or] at hbit
      rw [Nat.testBit_shiftLeft] at hbit
      have hsj_eq : 1 <<< j = 2 ^ j := by simp [Nat.shiftLeft_eq]
      have hsi_eq : 1 <<< i = 2 ^ i := by simp [Nat.shiftLeft_eq]
      rw [hsj_eq, hsi_eq] at hbit
      have hge : 2 ^ j ≤ v := by
        cases hd : decide (2 ^ j ≤ v) with
        | false => simp [hd] at hbit
        | true => exact of_decide_eq_true hd
      simp only [hge, decide_true, Bool.true_and, Nat.testBit_and, Nat.testBit_shiftRight] at hbit
      have h1 := ((Bool.and_eq_true _ _).mp hbit).1
      have h2 := ((Bool.and_eq_true _ _).mp hbit).2
      have h2i := ((Bool.and_eq_true _ _).mp h2).1
      have h2j := ((Bool.and_eq_true _ _).mp h2).2
      set b := v - 2 ^ j
      have hb_lt : b < 2 ^ n := lt_of_le_of_lt (Nat.sub_le _ _) hv
      rw [testBit_lowMask hb_lt] at h2i h2j
      have hbi : b.testBit i = false := by simpa using h2i
      have hbj : b.testBit j = false := by simpa using h2j
      have hbi_eq : 2 ^ i + b = b ||| (1 <<< i) := hadd_or b i hbi
      have hbj_eq : 2 ^ j + b = b ||| (1 <<< j) := hadd_or b j hbj
      have hv_eq : v = b ||| (1 <<< j) := by rw [← hbj_eq]; omega
      have hbi_lt : b ||| (1 <<< i) < 2 ^ n := by
        rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.or_lt_two_pow hb_lt (Nat.pow_lt_pow_right (by omega) hi)
      rw [hbi_eq] at h1
      have hdiff := evalPos_diff_eq (w := w) c (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) hbi hbj
      rw [hv_eq]
      have hpos_bi := hs.1 _ hbi_lt h1
      simp only [Nat.shiftLeft_eq, one_mul] at hdiff hpos_bi ⊢
      linarith
  · intro v hv hbit
    rw [Nat.testBit_or] at hbit
    cases hb1 : pn.2.testBit v with
    | true => exact hs.2 v hv hb1
    | false =>
      simp only [hb1, Bool.false_or] at hbit
      rw [Nat.testBit_shiftLeft] at hbit
      have hsj_eq : 1 <<< j = 2 ^ j := by simp [Nat.shiftLeft_eq]
      have hsi_eq : 1 <<< i = 2 ^ i := by simp [Nat.shiftLeft_eq]
      rw [hsj_eq, hsi_eq] at hbit
      have hge : 2 ^ i ≤ v := by
        cases hd : decide (2 ^ i ≤ v) with
        | false => simp [hd] at hbit
        | true => exact of_decide_eq_true hd
      simp only [hge, decide_true, Bool.true_and, Nat.testBit_and, Nat.testBit_shiftRight] at hbit
      have h1 := ((Bool.and_eq_true _ _).mp hbit).1
      have h2 := ((Bool.and_eq_true _ _).mp hbit).2
      have h2i := ((Bool.and_eq_true _ _).mp h2).1
      have h2j := ((Bool.and_eq_true _ _).mp h2).2
      set b := v - 2 ^ i
      have hb_lt : b < 2 ^ n := lt_of_le_of_lt (Nat.sub_le _ _) hv
      rw [testBit_lowMask hb_lt] at h2i h2j
      have hbi : b.testBit i = false := by simpa using h2i
      have hbj : b.testBit j = false := by simpa using h2j
      have hbi_eq : 2 ^ i + b = b ||| (1 <<< i) := hadd_or b i hbi
      have hbj_eq : 2 ^ j + b = b ||| (1 <<< j) := hadd_or b j hbj
      have hv_eq : v = b ||| (1 <<< i) := by rw [← hbi_eq]; omega
      have hbj_lt : b ||| (1 <<< j) < 2 ^ n := by
        rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.or_lt_two_pow hb_lt (Nat.pow_lt_pow_right (by omega) hj)
      rw [hbj_eq] at h1
      have hdiff := evalPos_diff_eq (w := w) c (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) hbi hbj
      rw [hv_eq]
      have hneg_bj := hs.2 _ hbj_lt h1
      simp only [Nat.shiftLeft_eq, one_mul] at hdiff hneg_bj ⊢
      linarith

private theorem stepOp_sound {n m : ℕ} {o : Fin m → ℕ}
    {w : Fin m → Fin n → ℝ} {c : Fin m → ℝ}
    (_ho_lt : ∀ p, o p < 2 ^ n) (hw : ∀ p i, 0 ≤ w p i)
    (hcov : ∀ u v, u < 2 ^ n → v < 2 ^ n →
      (∃ j : Fin n, u.testBit j.val ≠ v.testBit j.val ∧
        ∀ i : Fin n, i ≠ j → u.testBit i.val = v.testBit i.val) →
      ∃ p : Fin m, evalPos n (w p) (c p) (u ^^^ o p) * evalPos n (w p) (c p) (v ^^^ o p) < 0)
    {rows : List ℕ} (hrows : rows.length = m ∧ ∀ p : Fin m, rows.getD p.val 0 = o p)
    {stk stk' : List (List (ℕ × ℕ))} {code : ℕ}
    (hstep : stepOp n m rows ((List.range n).map (lowMask n)) ((1 <<< (2 ^ n)) - 1) stk code = some stk')
    (hvalid : ∃ st ∈ stk, StateSound n m w c st) :
    ∃ st ∈ stk', StateSound n m w c st := by
  cases stk with
  | nil => simp [stepOp] at hstep
  | cons st rest =>
    unfold stepOp at hstep
    dsimp only at hstep
    split_ifs at hstep with hk0 hp0 hboom hk1 hp1 hk2 harg2 hdisj2 hcond2 harg3
    · -- BOOM
      obtain ⟨rfl⟩ := hstep
      rcases hvalid with ⟨st0, hmem, hs0⟩
      rcases List.mem_cons.mp hmem with rfl | hmem_rest
      · exfalso
        have hp_lt : (code >>> 2) &&& 7 < m := hp0
        let pf : Fin m := ⟨(code >>> 2) &&& 7, hp_lt⟩
        have hnz : ((st0.getD pf.val (0, 0)).1 &&& (st0.getD pf.val (0, 0)).2) &&& ((1 <<< (2 ^ n)) - 1) ≠ 0 := by
          simpa using hboom
        obtain ⟨v, hv_bit⟩ : ∃ v, (((st0.getD pf.val (0, 0)).1 &&& (st0.getD pf.val (0, 0)).2) &&& ((1 <<< (2 ^ n)) - 1)).testBit v = true := by
          by_contra hall
          push Not at hall
          apply hnz
          apply Nat.eq_of_testBit_eq; intro v
          rw [Nat.zero_testBit]
          exact Bool.eq_false_iff.mpr (hall v)
        simp only [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one] at hv_bit
        have h12 := ((Bool.and_eq_true _ _).mp hv_bit).1
        have hv_lt : v < 2 ^ n := of_decide_eq_true ((Bool.and_eq_true _ _).mp hv_bit).2
        have hv1 := ((Bool.and_eq_true _ _).mp h12).1
        have hv2 := ((Bool.and_eq_true _ _).mp h12).2
        linarith [(hs0.2 pf).1 v hv_lt hv1, (hs0.2 pf).2 v hv_lt hv2]
      · exact ⟨st0, hmem_rest, hs0⟩
    · -- INC
      obtain ⟨rfl⟩ := hstep
      rcases hvalid with ⟨st0, hmem, hs0⟩
      rcases List.mem_cons.mp hmem with rfl | hmem_rest
      · let p := (code >>> 2) &&& 7
        have hp_lt : p < m := hp1
        refine ⟨listSet st0 p (incSat n ((List.range n).map (lowMask n)) (st0.getD p (0, 0))),
          List.mem_cons_self, by rw [listSet_length]; exact hs0.1, ?_⟩
        intro q
        by_cases hqp : q.val = p
        · have hqeq : q = ⟨p, hp_lt⟩ := Fin.ext hqp
          rw [hqeq, listSet_getD_eq _ _ _ _ (by rw [hs0.1]; exact hp_lt)]
          exact pairSound_incSat (hw ⟨p, hp_lt⟩) (c ⟨p, hp_lt⟩) (hs0.2 ⟨p, hp_lt⟩)
        · rw [listSet_getD_ne _ _ _ _ _ hqp]; exact hs0.2 q
      · exact ⟨st0, List.mem_cons_of_mem _ hmem_rest, hs0⟩
    · -- CMP
      obtain ⟨rfl⟩ := hstep
      rcases hvalid with ⟨st0, hmem, hs0⟩
      rcases List.mem_cons.mp hmem with rfl | hmem_rest
      · let p := (code >>> 2) &&& 7
        let i := (code >>> 5) &&& 7
        let j := (code >>> 8) &&& 7
        let a := code >>> 11
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at harg2
        obtain ⟨⟨⟨⟨hp_lt, hi_lt⟩, hj_lt⟩, hij⟩, ha_lt⟩ := harg2
        have hdisj : a &&& ((1 <<< i) ||| (1 <<< j)) = 0 := by simpa using hdisj2
        have hposA : (st0.getD p (0, 0)).1.testBit (a ||| (1 <<< j)) = true :=
          ((Bool.and_eq_true _ _).mp hcond2).1
        have hnegA : (st0.getD p (0, 0)).2.testBit (a ||| (1 <<< i)) = true :=
          ((Bool.and_eq_true _ _).mp hcond2).2
        refine ⟨listSet st0 p _, List.mem_cons_self, by rw [listSet_length]; exact hs0.1, ?_⟩
        intro q
        by_cases hqp : q.val = p
        · have hqeq : q = ⟨p, hp_lt⟩ := Fin.ext hqp
          rw [hqeq, listSet_getD_eq _ _ _ _ (by rw [hs0.1]; exact hp_lt)]
          exact pairSound_cmp (c ⟨p, hp_lt⟩) (hs0.2 ⟨p, hp_lt⟩) hi_lt hj_lt hij ha_lt hdisj hposA hnegA
        · rw [listSet_getD_ne _ _ _ _ _ hqp]; exact hs0.2 q
      · exact ⟨st0, List.mem_cons_of_mem _ hmem_rest, hs0⟩
    · -- SPLIT
      obtain ⟨rfl⟩ := hstep
      rcases hvalid with ⟨st0, hmem, hs0⟩
      rcases List.mem_cons.mp hmem with rfl | hmem_rest
      · let i := (code >>> 2) &&& 7
        let u := code >>> 5
        have h12 := ((Bool.and_eq_true _ _).mp harg3).1
        have hi_lt : i < n := of_decide_eq_true ((Bool.and_eq_true _ _).mp h12).1
        have hu_lt : u < 2 ^ n := of_decide_eq_true ((Bool.and_eq_true _ _).mp h12).2
        have hu_bi : u.testBit i = false := by
          have hb := ((Bool.and_eq_true _ _).mp harg3).2
          by_contra hne
          have htr : u.testBit i = true := by cases h : u.testBit i <;> simp_all
          simp [u, i, htr] at hb
        let v := u ||| (1 <<< i)
        have hv_lt : v < 2 ^ n := by
          dsimp only [v]; rw [Nat.shiftLeft_eq, one_mul]
          exact Nat.or_lt_two_pow hu_lt (Nat.pow_lt_pow_right (by omega) hi_lt)
        have hedge : ∃ j : Fin n, u.testBit j.val ≠ v.testBit j.val ∧
            ∀ t : Fin n, t ≠ j → u.testBit t.val = v.testBit t.val := by
          refine ⟨⟨i, hi_lt⟩, ?_, ?_⟩
          · dsimp only [v]; rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]; simp [hu_bi]
          · intro t ht
            have hne : i ≠ t.val := fun he => ht (Fin.ext he.symm)
            dsimp only [v]; rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]; simp [hne]
        obtain ⟨pf, hpf⟩ := hcov u v hu_lt hv_lt hedge
        let r := o pf
        have hr_eq : rows.getD pf.val 0 = r := hrows.2 pf
        let ou := u ^^^ r
        let ov := v ^^^ r
        let lo := if ou < ov then ou else ov
        let hi := if ou < ov then ov else ou
        have hlo_hi_sub : lo &&& hi = lo := by
          have hdiff_i : ∀ t, t ≠ i → ou.testBit t = ov.testBit t := fun t ht => by
            dsimp only [ou, ov, v]
            simp only [Nat.testBit_xor, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
            simp [Ne.symm ht]
          have hou_i : ou.testBit i = r.testBit i := by
            change (u ^^^ r).testBit i = r.testBit i
            rw [Nat.testBit_xor, hu_bi]
            cases r.testBit i <;> simp
          have hov_i : ov.testBit i = !r.testBit i := by
            change ((u ||| (1 <<< i)) ^^^ r).testBit i = !r.testBit i
            rw [Nat.testBit_xor, Nat.testBit_or, Nat.shiftLeft_eq, one_mul,
              Nat.testBit_two_pow]
            cases r.testBit i <;> simp
          by_cases hri : r.testBit i = false
          · have hlt_uv : ou < ov := by
              have hxor_eq : ov = ou ||| 2 ^ i := by
                apply Nat.eq_of_testBit_eq; intro t
                rw [Nat.testBit_or, Nat.testBit_two_pow]
                by_cases ht : t = i
                · subst ht; simp [hou_i, hov_i, hri]
                · simp [Ne.symm ht, hdiff_i t ht]
              have h0 : ou.testBit i = false := by simp [hou_i, hri]
              rw [hxor_eq, nat_or_eq_add (by
                apply Nat.eq_of_testBit_eq; intro t
                rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
                by_cases ht : t = i
                · subst ht; simp [h0]
                · simp [Ne.symm ht])]
              exact Nat.lt_add_of_pos_right (Nat.pow_pos (by omega))
            simp only [lo, hi, hlt_uv, ↓reduceIte]
            apply Nat.eq_of_testBit_eq; intro t
            rw [Nat.testBit_and]
            by_cases ht : t = i
            · subst ht; simp [hou_i, hri]
            · rw [hdiff_i t ht]; cases ov.testBit t <;> simp
          · have hrt : r.testBit i = true := by cases h : r.testBit i <;> simp_all
            have hlt_vu : ov < ou := by
              have hxor_eq : ou = ov ||| 2 ^ i := by
                apply Nat.eq_of_testBit_eq; intro t
                rw [Nat.testBit_or, Nat.testBit_two_pow]
                by_cases ht : t = i
                · subst ht; simp [hou_i, hov_i, hrt]
                · simp [Ne.symm ht, hdiff_i t ht]
              have h0 : ov.testBit i = false := by simp [hov_i, hrt]
              rw [hxor_eq, nat_or_eq_add (by
                apply Nat.eq_of_testBit_eq; intro t
                rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
                by_cases ht : t = i
                · subst ht; simp [h0]
                · simp [Ne.symm ht])]
              exact Nat.lt_add_of_pos_right (Nat.pow_pos (by omega))
            simp only [lo, hi, Nat.not_lt.mpr hlt_vu.le, ↓reduceIte]
            apply Nat.eq_of_testBit_eq; intro t
            rw [Nat.testBit_and]
            by_cases ht : t = i
            · subst ht; simp [hov_i, hrt]
            · rw [hdiff_i t ht]; cases ov.testBit t <;> simp
        have hlo_le_hi : evalPos n (w pf) (c pf) lo ≤ evalPos n (w pf) (c pf) hi :=
          evalPos_mono (hw pf) (c pf) hlo_hi_sub
        have hprod : evalPos n (w pf) (c pf) lo * evalPos n (w pf) (c pf) hi < 0 := by
          dsimp only [lo, hi]; split_ifs
          · exact hpf
          · rw [mul_comm]; exact hpf
        have hlo_neg : evalPos n (w pf) (c pf) lo < 0 := by nlinarith
        have hhi_pos : 0 < evalPos n (w pf) (c pf) hi := by nlinarith
        let pn := st0.getD pf.val (0, 0)
        refine ⟨listSet st0 pf.val (pn.1 ||| (1 <<< hi), pn.2 ||| (1 <<< lo)), ?_, ?_⟩
        · apply List.mem_append_left
          rw [List.mem_map]
          refine ⟨pf.val, List.mem_range.mpr pf.isLt, ?_⟩
          simp only [hr_eq]; rfl
        · refine ⟨by rw [listSet_length]; exact hs0.1, fun q => ?_⟩
          by_cases hqp : q.val = pf.val
          · rw [hqp, listSet_getD_eq _ _ _ _ (by rw [hs0.1]; exact pf.isLt)]
            rw [show q = pf from Fin.ext hqp]
            constructor
            · intro x hx hbx
              rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at hbx
              by_cases hxh : hi = x
              · subst hxh; exact hhi_pos
              · simp [hxh] at hbx; exact (hs0.2 pf).1 x hx hbx
            · intro x hx hbx
              rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at hbx
              by_cases hxl : lo = x
              · subst hxl; exact hlo_neg
              · simp [hxl] at hbx; exact (hs0.2 pf).2 x hx hbx
          · rw [listSet_getD_ne _ _ _ _ _ hqp]; exact hs0.2 q
      · exact ⟨st0, List.mem_append_right _ hmem_rest, hs0⟩

theorem runOps_sound {n m : ℕ} {o : Fin m → ℕ}
    {w : Fin m → Fin n → ℝ} {c : Fin m → ℝ}
    (ho_lt : ∀ p, o p < 2 ^ n) (hw : ∀ p i, 0 ≤ w p i)
    (hcov : ∀ u v, u < 2 ^ n → v < 2 ^ n →
      (∃ j : Fin n, u.testBit j.val ≠ v.testBit j.val ∧
        ∀ i : Fin n, i ≠ j → u.testBit i.val = v.testBit i.val) →
      ∃ p : Fin m, evalPos n (w p) (c p) (u ^^^ o p) * evalPos n (w p) (c p) (v ^^^ o p) < 0)
    {rows : List ℕ} (hrows : rows.length = m ∧ ∀ p : Fin m, rows.getD p.val 0 = o p)
    (ops : List ℕ) (stk : List (List (ℕ × ℕ)))
    (hok : runOps n m rows ((List.range n).map (lowMask n)) ((1 <<< (2 ^ n)) - 1) stk ops = true)
    (hvalid : ∃ st ∈ stk, StateSound n m w c st) : False := by
  induction ops generalizing stk with
  | nil =>
    cases stk with
    | nil => rcases hvalid with ⟨_, hmem, _⟩; cases hmem
    | cons _ _ => simp [runOps] at hok
  | cons code rest ih =>
    unfold runOps at hok
    cases hs : stepOp n m rows ((List.range n).map (lowMask n)) ((1 <<< (2 ^ n)) - 1) stk code with
    | none => simp [hs] at hok
    | some stk' =>
      simp only [hs] at hok
      exact ih stk' hok (stepOp_sound ho_lt hw hcov hrows hs hvalid)

/-- Main soundness theorem: if `checkMatrix n m k rows ops = true`, then no `ValidLayerSystem`
exists for the corresponding orientation mask `o`. -/
theorem checkMatrix_sound {n m k : ℕ} {rows ops : List ℕ}
    (hok : checkMatrix n m k rows ops = true)
    {o : Fin m → ℕ} (hrows : ∀ p : Fin m, rows.getD p.val 0 = o p) :
    ¬ ValidLayerSystem n m k o := by
  intro ⟨ho_lt, w, c, hw, hneg, hpos, hcov⟩
  unfold checkMatrix at hok
  have hlen : rows.length = m := by
    have := ((Bool.and_eq_true _ _).mp hok).1
    exact of_decide_eq_true this
  have hrun := ((Bool.and_eq_true _ _).mp hok).2
  have hinit_pair : ∀ p : Fin m, PairSound n (w p) (c p) (initPair n k) := by
    intro p; unfold initPair
    constructor
    · intro v hv hbit
      have hgen : ∀ (l : List ℕ),
          (l.foldr (fun x acc => if k ≤ popcntNat n x then (1 <<< x) ||| acc else acc) 0).testBit v =
            decide (v ∈ l ∧ k ≤ popcntNat n v) := by
        intro l; induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.foldr_cons, List.mem_cons]
          by_cases hx : k ≤ popcntNat n x
          · simp only [hx, ↓reduceIte, Nat.testBit_or, ih]
            rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
            by_cases hxv : x = v
            · subst hxv; simp [hx]
            · simp [hxv, Ne.symm hxv]
          · simp only [hx, ↓reduceIte, ih]
            by_cases hxv : x = v
            · subst hxv; simp [hx]
            · simp [Ne.symm hxv]
      rw [hgen] at hbit
      have hk := (of_decide_eq_true hbit).2
      rw [popcntNat_eq] at hk
      exact hpos p v hv hk
    · intro v hv hbit
      have hgen : ∀ (l : List ℕ),
          (l.foldr (fun x acc => if popcntNat n x ≤ n - k then (1 <<< x) ||| acc else acc) 0).testBit v =
            decide (v ∈ l ∧ popcntNat n v ≤ n - k) := by
        intro l; induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.foldr_cons, List.mem_cons]
          by_cases hx : popcntNat n x ≤ n - k
          · simp only [hx, ↓reduceIte, Nat.testBit_or, ih]
            rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
            by_cases hxv : x = v
            · subst hxv; simp [hx]
            · simp [hxv, Ne.symm hxv]
          · simp only [hx, ↓reduceIte, ih]
            by_cases hxv : x = v
            · subst hxv; simp [hx]
            · simp [Ne.symm hxv]
      rw [hgen] at hbit
      have hk := (of_decide_eq_true hbit).2
      rw [popcntNat_eq] at hk
      exact hneg p v hv hk
  have hinit_state : StateSound n m w c ((List.range m).map (fun _ => initPair n k)) := by
    refine ⟨by simp, fun p => ?_⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range p.isLt, Option.map_some, Option.getD_some]
    exact hinit_pair p
  exact runOps_sound ho_lt hw hcov ⟨hlen, hrows⟩ ops _ hrun ⟨_, List.mem_cons_self, hinit_state⟩

end Hypercube110a
