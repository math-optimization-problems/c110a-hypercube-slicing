module
/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file ../LICENSE.
-/

public import Hypercube110a.Symmetry

namespace Hypercube110a

/-! ## Case `n=2, m=1, k=1` -/
private def lows_n2_m1 : List ℕ := [5, 3]
private def vMask_n2_m1 : ℕ := 15
private def initP_n2_m1 : ℕ × ℕ := (14, 7)
private theorem lows_n2_m1_eq : lows_n2_m1 = (List.range 2).map (lowMask 2) := by decide +kernel
private theorem vMask_n2_m1_eq : vMask_n2_m1 = (1 <<< (2 ^ 2)) - 1 := by decide +kernel
private theorem initP_n2_m1_eq : initP_n2_m1 = initPair 2 1 := by decide +kernel
private def lv_n2_m1_0 : List (List ℕ) := [
  []
]
private def lv_n2_m1_1 : List (List ℕ) := [
  [0]
]
private def lv_n2_m1_2 : List (List ℕ) := [
  [0, 0]
]
private theorem ref_n2_m1_0 : PrefixExcluded 2 1 1 [0, 0] := by
  refine prefixExcluded_of_checkMatrix (rows := [0]) (ops := [0])
    (by decide +kernel) ?_
  rw [← checkMatrixWith_eq 2 1 1 lows_n2_m1_eq vMask_n2_m1_eq initP_n2_m1_eq]
  decide +kernel
private theorem excl_n2_m1_2 : ∀ pref ∈ lv_n2_m1_2, PrefixExcluded 2 1 1 pref := by
  intro pref hpref
  simp only [lv_n2_m1_2, List.mem_cons, List.not_mem_nil, or_false] at hpref
  subst hpref; exact ref_n2_m1_0
private def wt_n2_m1_1 : List (ℕ × ℕ × ℕ × List ℕ × ℕ × List ℕ × ℕ) := [
  (0, 0, 0, [0], 0, [0, 1], 0)
]
private theorem tr_ok_n2_m1_1 : checkTransSub 1 1 lv_n2_m1_1 lv_n2_m1_2 0 wt_n2_m1_1 = true := by decide +kernel
private theorem excl_n2_m1_1 : ∀ pref ∈ lv_n2_m1_1, PrefixExcluded 2 1 1 pref := by
  have hlen : ∀ pref ∈ lv_n2_m1_1, pref.length = 1 := by decide +kernel
  have hpt : ∀ t : ℕ, t < lv_n2_m1_1.length * (1 <<< (1 - 1)) →
      let half := 1 <<< (1 - 1)
      ∃ (canIdx : ℕ) (rp : List ℕ) (base : ℕ) (cp : List ℕ) (cf : ℕ),
        checkOneTrans 1 1 lv_n2_m1_2 (lv_n2_m1_1.getD (t / half) []) (t % half) canIdx rp base cp cf = true := by
    intro t ht
    exact checkTransSub_pointwise tr_ok_n2_m1_1 t (Nat.zero_le _) (by simpa [lv_n2_m1_1, wt_n2_m1_1] using ht)
  have hsi := prefixExcluded_of_pointwise_trans (by omega : 1 ≤ 1) (by omega : 1 + 1 ≤ 2) (by omega) hlen excl_n2_m1_2 hpt
  intro pref hpref
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hpref
  simpa [List.getD_eq_getElem?_getD, hidx] using hsi idx hidx
private def wt_n2_m1_0 : List (ℕ × ℕ × ℕ × List ℕ × ℕ × List ℕ × ℕ) := [
  (0, 0, 0, [0], 0, [0], 0)
]
private theorem tr_ok_n2_m1_0 : checkTransSub 1 0 lv_n2_m1_0 lv_n2_m1_1 0 wt_n2_m1_0 = true := by decide +kernel
private theorem excl_n2_m1_0 : ∀ pref ∈ lv_n2_m1_0, PrefixExcluded 2 1 1 pref := by
  have hlen : ∀ pref ∈ lv_n2_m1_0, pref.length = 0 := by decide +kernel
  have hpt : ∀ t : ℕ, t < lv_n2_m1_0.length * (1 <<< (1 - 1)) →
      let half := 1 <<< (1 - 1)
      ∃ (canIdx : ℕ) (rp : List ℕ) (base : ℕ) (cp : List ℕ) (cf : ℕ),
        checkOneTrans 1 0 lv_n2_m1_1 (lv_n2_m1_0.getD (t / half) []) (t % half) canIdx rp base cp cf = true := by
    intro t ht
    exact checkTransSub_pointwise tr_ok_n2_m1_0 t (Nat.zero_le _) (by simpa [lv_n2_m1_0, wt_n2_m1_0] using ht)
  have hsi := prefixExcluded_of_pointwise_trans (by omega : 1 ≤ 1) (by omega : 0 + 1 ≤ 2) (by omega) hlen excl_n2_m1_1 hpt
  intro pref hpref
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hpref
  simpa [List.getD_eq_getElem?_getD, hidx] using hsi idx hidx
public theorem not_coversCube_n2_m1 (hprev : ¬ CoversCube 1 (1 - 1)) : ¬ CoversCube 2 1 :=
  not_coversCube_of_prefixExcluded_nil (n := 2) (m := 1) (k := 1) (by omega) (by omega) hprev (excl_n2_m1_0 [] (by decide))

/-! ## Case `n=3, m=2, k=2` -/
private def lows_n3_m2 : List ℕ := [85, 51, 15]
private def vMask_n3_m2 : ℕ := 255
private def initP_n3_m2 : ℕ × ℕ := (232, 23)
private theorem lows_n3_m2_eq : lows_n3_m2 = (List.range 3).map (lowMask 3) := by decide +kernel
private theorem vMask_n3_m2_eq : vMask_n3_m2 = (1 <<< (2 ^ 3)) - 1 := by decide +kernel
private theorem initP_n3_m2_eq : initP_n3_m2 = initPair 3 2 := by decide +kernel
private def lv_n3_m2_0 : List (List ℕ) := [
  []
]
private def lv_n3_m2_1 : List (List ℕ) := [
  [0]
]
private def lv_n3_m2_2 : List (List ℕ) := [
  [0, 0],
  [0, 1]
]
private def lv_n3_m2_3 : List (List ℕ) := [
  [0, 0, 0],
  [0, 0, 1]
]
private theorem ref_n3_m2_0 : PrefixExcluded 3 2 2 [0, 0, 0] := by
  refine prefixExcluded_of_checkMatrix (rows := [0, 0]) (ops := [3, 0, 4])
    (by decide +kernel) ?_
  rw [← checkMatrixWith_eq 3 2 2 lows_n3_m2_eq vMask_n3_m2_eq initP_n3_m2_eq]
  decide +kernel
private theorem ref_n3_m2_1 : PrefixExcluded 3 2 2 [0, 0, 1] := by
  refine prefixExcluded_of_checkMatrix (rows := [4, 0]) (ops := [11, 0, 4])
    (by decide +kernel) ?_
  rw [← checkMatrixWith_eq 3 2 2 lows_n3_m2_eq vMask_n3_m2_eq initP_n3_m2_eq]
  decide +kernel
private theorem excl_n3_m2_3 : ∀ pref ∈ lv_n3_m2_3, PrefixExcluded 3 2 2 pref := by
  intro pref hpref
  simp only [lv_n3_m2_3, List.mem_cons, List.not_mem_nil, or_false] at hpref
  rcases hpref with rfl | rfl
  · exact ref_n3_m2_0
  · exact ref_n3_m2_1
private def wt_n3_m2_2 : List (ℕ × ℕ × ℕ × List ℕ × ℕ × List ℕ × ℕ) := [
  (0, 0, 0, [1, 0], 0, [0, 1, 2], 0),
  (0, 1, 1, [1, 0], 0, [0, 1, 2], 4),
  (1, 0, 1, [1, 0], 0, [0, 2, 1], 2),
  (1, 1, 1, [1, 0], 1, [1, 2, 0], 1)
]
private theorem tr_ok_n3_m2_2 : checkTransSub 2 2 lv_n3_m2_2 lv_n3_m2_3 0 wt_n3_m2_2 = true := by decide +kernel
private theorem excl_n3_m2_2 : ∀ pref ∈ lv_n3_m2_2, PrefixExcluded 3 2 2 pref := by
  have hlen : ∀ pref ∈ lv_n3_m2_2, pref.length = 2 := by decide +kernel
  have hpt : ∀ t : ℕ, t < lv_n3_m2_2.length * (1 <<< (2 - 1)) →
      let half := 1 <<< (2 - 1)
      ∃ (canIdx : ℕ) (rp : List ℕ) (base : ℕ) (cp : List ℕ) (cf : ℕ),
        checkOneTrans 2 2 lv_n3_m2_3 (lv_n3_m2_2.getD (t / half) []) (t % half) canIdx rp base cp cf = true := by
    intro t ht
    exact checkTransSub_pointwise tr_ok_n3_m2_2 t (Nat.zero_le _) (by simpa [lv_n3_m2_2, wt_n3_m2_2] using ht)
  have hsi := prefixExcluded_of_pointwise_trans (by omega : 1 ≤ 2) (by omega : 2 + 1 ≤ 3) (by omega) hlen excl_n3_m2_3 hpt
  intro pref hpref
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hpref
  simpa [List.getD_eq_getElem?_getD, hidx] using hsi idx hidx
private def wt_n3_m2_1 : List (ℕ × ℕ × ℕ × List ℕ × ℕ × List ℕ × ℕ) := [
  (0, 0, 0, [1, 0], 0, [0, 1], 0),
  (0, 1, 1, [1, 0], 0, [0, 1], 2)
]
private theorem tr_ok_n3_m2_1 : checkTransSub 2 1 lv_n3_m2_1 lv_n3_m2_2 0 wt_n3_m2_1 = true := by decide +kernel
private theorem excl_n3_m2_1 : ∀ pref ∈ lv_n3_m2_1, PrefixExcluded 3 2 2 pref := by
  have hlen : ∀ pref ∈ lv_n3_m2_1, pref.length = 1 := by decide +kernel
  have hpt : ∀ t : ℕ, t < lv_n3_m2_1.length * (1 <<< (2 - 1)) →
      let half := 1 <<< (2 - 1)
      ∃ (canIdx : ℕ) (rp : List ℕ) (base : ℕ) (cp : List ℕ) (cf : ℕ),
        checkOneTrans 2 1 lv_n3_m2_2 (lv_n3_m2_1.getD (t / half) []) (t % half) canIdx rp base cp cf = true := by
    intro t ht
    exact checkTransSub_pointwise tr_ok_n3_m2_1 t (Nat.zero_le _) (by simpa [lv_n3_m2_1, wt_n3_m2_1] using ht)
  have hsi := prefixExcluded_of_pointwise_trans (by omega : 1 ≤ 2) (by omega : 1 + 1 ≤ 3) (by omega) hlen excl_n3_m2_2 hpt
  intro pref hpref
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hpref
  simpa [List.getD_eq_getElem?_getD, hidx] using hsi idx hidx
private def wt_n3_m2_0 : List (ℕ × ℕ × ℕ × List ℕ × ℕ × List ℕ × ℕ) := [
  (0, 0, 0, [1, 0], 0, [0], 0),
  (0, 1, 0, [1, 0], 1, [0], 0)
]
private theorem tr_ok_n3_m2_0 : checkTransSub 2 0 lv_n3_m2_0 lv_n3_m2_1 0 wt_n3_m2_0 = true := by decide +kernel
private theorem excl_n3_m2_0 : ∀ pref ∈ lv_n3_m2_0, PrefixExcluded 3 2 2 pref := by
  have hlen : ∀ pref ∈ lv_n3_m2_0, pref.length = 0 := by decide +kernel
  have hpt : ∀ t : ℕ, t < lv_n3_m2_0.length * (1 <<< (2 - 1)) →
      let half := 1 <<< (2 - 1)
      ∃ (canIdx : ℕ) (rp : List ℕ) (base : ℕ) (cp : List ℕ) (cf : ℕ),
        checkOneTrans 2 0 lv_n3_m2_1 (lv_n3_m2_0.getD (t / half) []) (t % half) canIdx rp base cp cf = true := by
    intro t ht
    exact checkTransSub_pointwise tr_ok_n3_m2_0 t (Nat.zero_le _) (by simpa [lv_n3_m2_0, wt_n3_m2_0] using ht)
  have hsi := prefixExcluded_of_pointwise_trans (by omega : 1 ≤ 2) (by omega : 0 + 1 ≤ 3) (by omega) hlen excl_n3_m2_1 hpt
  intro pref hpref
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hpref
  simpa [List.getD_eq_getElem?_getD, hidx] using hsi idx hidx
public theorem not_coversCube_n3_m2 (hprev : ¬ CoversCube 2 (2 - 1)) : ¬ CoversCube 3 2 :=
  not_coversCube_of_prefixExcluded_nil (n := 3) (m := 2) (k := 2) (by omega) (by omega) hprev (excl_n3_m2_0 [] (by decide))

/-! ## Case `n=4, m=3, k=3` -/
private def lows_n4_m3 : List ℕ := [21845, 13107, 3855, 255]
private def vMask_n4_m3 : ℕ := 65535
private def initP_n4_m3 : ℕ × ℕ := (59520, 279)
private theorem lows_n4_m3_eq : lows_n4_m3 = (List.range 4).map (lowMask 4) := by decide +kernel
private theorem vMask_n4_m3_eq : vMask_n4_m3 = (1 <<< (2 ^ 4)) - 1 := by decide +kernel
private theorem initP_n4_m3_eq : initP_n4_m3 = initPair 4 3 := by decide +kernel
private def lv_n4_m3_0 : List (List ℕ) := [
  []
]
private def lv_n4_m3_1 : List (List ℕ) := [
  [0]
]
private def lv_n4_m3_2 : List (List ℕ) := [
  [0, 0],
  [0, 1]
]
private def lv_n4_m3_3 : List (List ℕ) := [
  [0, 0, 0],
  [0, 0, 1],
  [0, 1, 2]
]
private def lv_n4_m3_4 : List (List ℕ) := [
  [0, 0, 0, 0],
  [0, 0, 0, 1],
  [0, 0, 1, 1],
  [0, 0, 1, 2],
  [0, 1, 2, 3]
]
private theorem ref_n4_m3_0 : PrefixExcluded 4 3 3 [0, 0, 0, 0] := by
  refine prefixExcluded_of_checkMatrix (rows := [0, 0, 0]) (ops := [3, 0, 4, 8])
    (by decide +kernel) ?_
  rw [← checkMatrixWith_eq 4 3 3 lows_n4_m3_eq vMask_n4_m3_eq initP_n4_m3_eq]
  decide +kernel
private theorem ref_n4_m3_1 : PrefixExcluded 4 3 3 [0, 0, 0, 1] := by
  refine prefixExcluded_of_checkMatrix (rows := [8, 0, 0]) (ops := [15, 0, 4, 8])
    (by decide +kernel) ?_
  rw [← checkMatrixWith_eq 4 3 3 lows_n4_m3_eq vMask_n4_m3_eq initP_n4_m3_eq]
  decide +kernel
private theorem ref_n4_m3_2 : PrefixExcluded 4 3 3 [0, 0, 1, 1] := by
  refine prefixExcluded_of_checkMatrix (rows := [12, 0, 0]) (ops := [3, 11, 0, 4, 8, 4, 8])
    (by decide +kernel) ?_
  rw [← checkMatrixWith_eq 4 3 3 lows_n4_m3_eq vMask_n4_m3_eq initP_n4_m3_eq]
  decide +kernel
private theorem ref_n4_m3_3 : PrefixExcluded 4 3 3 [0, 0, 1, 2] := by
  refine prefixExcluded_of_checkMatrix (rows := [4, 8, 0]) (ops := [11, 0, 15, 131, 0, 4, 135, 0, 4, 167, 239, 0, 4, 8, 4, 8, 4, 8, 8])
    (by decide +kernel) ?_
  rw [← checkMatrixWith_eq 4 3 3 lows_n4_m3_eq vMask_n4_m3_eq initP_n4_m3_eq]
  decide +kernel
private theorem ref_n4_m3_4 : PrefixExcluded 4 3 3 [0, 1, 2, 3] := by
  refine prefixExcluded_of_checkMatrix (rows := [10, 12, 0]) (ops := [3, 7, 0, 15, 0, 4, 8, 8, 11, 15, 0, 4, 8, 4, 8, 8])
    (by decide +kernel) ?_
  rw [← checkMatrixWith_eq 4 3 3 lows_n4_m3_eq vMask_n4_m3_eq initP_n4_m3_eq]
  decide +kernel
private theorem excl_n4_m3_4 : ∀ pref ∈ lv_n4_m3_4, PrefixExcluded 4 3 3 pref := by
  intro pref hpref
  simp only [lv_n4_m3_4, List.mem_cons, List.not_mem_nil, or_false] at hpref
  rcases hpref with rfl | rfl | rfl | rfl | rfl
  · exact ref_n4_m3_0
  · exact ref_n4_m3_1
  · exact ref_n4_m3_2
  · exact ref_n4_m3_3
  · exact ref_n4_m3_4
private def wt_n4_m3_3 : List (ℕ × ℕ × ℕ × List ℕ × ℕ × List ℕ × ℕ) := [
  (0, 0, 0, [1, 2, 0], 0, [0, 1, 2, 3], 0),
  (0, 1, 1, [0, 2, 1], 0, [0, 1, 2, 3], 0),
  (0, 2, 1, [1, 2, 0], 0, [0, 1, 2, 3], 0),
  (0, 3, 1, [2, 1, 0], 0, [0, 1, 2, 3], 8),
  (1, 0, 1, [0, 2, 1], 0, [0, 1, 3, 2], 0),
  (1, 1, 2, [0, 2, 1], 0, [0, 1, 2, 3], 0),
  (1, 2, 3, [0, 1, 2], 0, [0, 1, 2, 3], 0),
  (1, 3, 3, [0, 2, 1], 0, [0, 1, 2, 3], 8),
  (2, 0, 3, [0, 1, 2], 0, [0, 3, 1, 2], 0),
  (2, 1, 3, [0, 2, 1], 1, [1, 3, 0, 2], 4),
  (2, 2, 3, [1, 2, 0], 2, [2, 3, 0, 1], 2),
  (2, 3, 4, [1, 2, 0], 0, [0, 2, 3, 1], 10)
]
private theorem tr_ok_n4_m3_3 : checkTransSub 3 3 lv_n4_m3_3 lv_n4_m3_4 0 wt_n4_m3_3 = true := by decide +kernel
private theorem excl_n4_m3_3 : ∀ pref ∈ lv_n4_m3_3, PrefixExcluded 4 3 3 pref := by
  have hlen : ∀ pref ∈ lv_n4_m3_3, pref.length = 3 := by decide +kernel
  have hpt : ∀ t : ℕ, t < lv_n4_m3_3.length * (1 <<< (3 - 1)) →
      let half := 1 <<< (3 - 1)
      ∃ (canIdx : ℕ) (rp : List ℕ) (base : ℕ) (cp : List ℕ) (cf : ℕ),
        checkOneTrans 3 3 lv_n4_m3_4 (lv_n4_m3_3.getD (t / half) []) (t % half) canIdx rp base cp cf = true := by
    intro t ht
    exact checkTransSub_pointwise tr_ok_n4_m3_3 t (Nat.zero_le _) (by simpa [lv_n4_m3_3, wt_n4_m3_3] using ht)
  have hsi := prefixExcluded_of_pointwise_trans (by omega : 1 ≤ 3) (by omega : 3 + 1 ≤ 4) (by omega) hlen excl_n4_m3_4 hpt
  intro pref hpref
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hpref
  simpa [List.getD_eq_getElem?_getD, hidx] using hsi idx hidx
private def wt_n4_m3_2 : List (ℕ × ℕ × ℕ × List ℕ × ℕ × List ℕ × ℕ) := [
  (0, 0, 0, [1, 2, 0], 0, [0, 1, 2], 0),
  (0, 1, 1, [0, 2, 1], 0, [0, 1, 2], 0),
  (0, 2, 1, [1, 2, 0], 0, [0, 1, 2], 0),
  (0, 3, 1, [2, 1, 0], 0, [0, 1, 2], 4),
  (1, 0, 1, [0, 2, 1], 0, [0, 2, 1], 0),
  (1, 1, 1, [0, 2, 1], 1, [1, 2, 0], 0),
  (1, 2, 2, [1, 2, 0], 2, [2, 0, 1], 2),
  (1, 3, 2, [1, 2, 0], 3, [2, 1, 0], 1)
]
private theorem tr_ok_n4_m3_2 : checkTransSub 3 2 lv_n4_m3_2 lv_n4_m3_3 0 wt_n4_m3_2 = true := by decide +kernel
private theorem excl_n4_m3_2 : ∀ pref ∈ lv_n4_m3_2, PrefixExcluded 4 3 3 pref := by
  have hlen : ∀ pref ∈ lv_n4_m3_2, pref.length = 2 := by decide +kernel
  have hpt : ∀ t : ℕ, t < lv_n4_m3_2.length * (1 <<< (3 - 1)) →
      let half := 1 <<< (3 - 1)
      ∃ (canIdx : ℕ) (rp : List ℕ) (base : ℕ) (cp : List ℕ) (cf : ℕ),
        checkOneTrans 3 2 lv_n4_m3_3 (lv_n4_m3_2.getD (t / half) []) (t % half) canIdx rp base cp cf = true := by
    intro t ht
    exact checkTransSub_pointwise tr_ok_n4_m3_2 t (Nat.zero_le _) (by simpa [lv_n4_m3_2, wt_n4_m3_2] using ht)
  have hsi := prefixExcluded_of_pointwise_trans (by omega : 1 ≤ 3) (by omega : 2 + 1 ≤ 4) (by omega) hlen excl_n4_m3_3 hpt
  intro pref hpref
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hpref
  simpa [List.getD_eq_getElem?_getD, hidx] using hsi idx hidx
private def wt_n4_m3_1 : List (ℕ × ℕ × ℕ × List ℕ × ℕ × List ℕ × ℕ) := [
  (0, 0, 0, [1, 2, 0], 0, [0, 1], 0),
  (0, 1, 1, [0, 2, 1], 0, [0, 1], 0),
  (0, 2, 1, [1, 2, 0], 0, [0, 1], 0),
  (0, 3, 1, [2, 1, 0], 0, [0, 1], 2)
]
private theorem tr_ok_n4_m3_1 : checkTransSub 3 1 lv_n4_m3_1 lv_n4_m3_2 0 wt_n4_m3_1 = true := by decide +kernel
private theorem excl_n4_m3_1 : ∀ pref ∈ lv_n4_m3_1, PrefixExcluded 4 3 3 pref := by
  have hlen : ∀ pref ∈ lv_n4_m3_1, pref.length = 1 := by decide +kernel
  have hpt : ∀ t : ℕ, t < lv_n4_m3_1.length * (1 <<< (3 - 1)) →
      let half := 1 <<< (3 - 1)
      ∃ (canIdx : ℕ) (rp : List ℕ) (base : ℕ) (cp : List ℕ) (cf : ℕ),
        checkOneTrans 3 1 lv_n4_m3_2 (lv_n4_m3_1.getD (t / half) []) (t % half) canIdx rp base cp cf = true := by
    intro t ht
    exact checkTransSub_pointwise tr_ok_n4_m3_1 t (Nat.zero_le _) (by simpa [lv_n4_m3_1, wt_n4_m3_1] using ht)
  have hsi := prefixExcluded_of_pointwise_trans (by omega : 1 ≤ 3) (by omega : 1 + 1 ≤ 4) (by omega) hlen excl_n4_m3_2 hpt
  intro pref hpref
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hpref
  simpa [List.getD_eq_getElem?_getD, hidx] using hsi idx hidx
private def wt_n4_m3_0 : List (ℕ × ℕ × ℕ × List ℕ × ℕ × List ℕ × ℕ) := [
  (0, 0, 0, [1, 2, 0], 0, [0], 0),
  (0, 1, 0, [1, 2, 0], 1, [0], 0),
  (0, 2, 0, [1, 2, 0], 2, [0], 0),
  (0, 3, 0, [1, 2, 0], 3, [0], 0)
]
private theorem tr_ok_n4_m3_0 : checkTransSub 3 0 lv_n4_m3_0 lv_n4_m3_1 0 wt_n4_m3_0 = true := by decide +kernel
private theorem excl_n4_m3_0 : ∀ pref ∈ lv_n4_m3_0, PrefixExcluded 4 3 3 pref := by
  have hlen : ∀ pref ∈ lv_n4_m3_0, pref.length = 0 := by decide +kernel
  have hpt : ∀ t : ℕ, t < lv_n4_m3_0.length * (1 <<< (3 - 1)) →
      let half := 1 <<< (3 - 1)
      ∃ (canIdx : ℕ) (rp : List ℕ) (base : ℕ) (cp : List ℕ) (cf : ℕ),
        checkOneTrans 3 0 lv_n4_m3_1 (lv_n4_m3_0.getD (t / half) []) (t % half) canIdx rp base cp cf = true := by
    intro t ht
    exact checkTransSub_pointwise tr_ok_n4_m3_0 t (Nat.zero_le _) (by simpa [lv_n4_m3_0, wt_n4_m3_0] using ht)
  have hsi := prefixExcluded_of_pointwise_trans (by omega : 1 ≤ 3) (by omega : 0 + 1 ≤ 4) (by omega) hlen excl_n4_m3_1 hpt
  intro pref hpref
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hpref
  simpa [List.getD_eq_getElem?_getD, hidx] using hsi idx hidx
public theorem not_coversCube_n4_m3 (hprev : ¬ CoversCube 3 (3 - 1)) : ¬ CoversCube 4 3 :=
  not_coversCube_of_prefixExcluded_nil (n := 4) (m := 3) (k := 3) (by omega) (by omega) hprev (excl_n4_m3_0 [] (by decide))

end Hypercube110a
