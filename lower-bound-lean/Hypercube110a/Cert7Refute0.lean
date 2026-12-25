module
/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file ../LICENSE.
-/

public import Hypercube110a.Cert7Levels

namespace Hypercube110a

private def ref7_cols_0 : List ℕ := [0, 0, 0, 0, 0, 0, 0]
private def ref7_rows_0 : List ℕ := [0, 0, 0, 0, 0]
private def ref7_ops_0 : List ℕ := [3, 0, 4, 8, 12, 16]
theorem ref7_chk_0 : checkColsMatchRows 7 5 ref7_cols_0 ref7_rows_0 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_0 ref7_ops_0 = true := by decide +kernel
theorem ref7_excl_0 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 0 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_0
  have heq : lv_n7_m5_7.getD 0 [] = ref7_cols_0 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_0) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_1 : List ℕ := [0, 0, 0, 0, 0, 0, 1]
private def ref7_rows_1 : List ℕ := [64, 0, 0, 0, 0]
private def ref7_ops_1 : List ℕ := [3, 0, 4, 8, 12, 16]
theorem ref7_chk_1 : checkColsMatchRows 7 5 ref7_cols_1 ref7_rows_1 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_1 ref7_ops_1 = true := by decide +kernel
theorem ref7_excl_1 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 1 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_1
  have heq : lv_n7_m5_7.getD 1 [] = ref7_cols_1 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_1) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_2 : List ℕ := [0, 0, 0, 0, 0, 0, 3]
private def ref7_rows_2 : List ℕ := [64, 64, 0, 0, 0]
private def ref7_ops_2 : List ℕ := [3, 0, 4, 8, 12, 16]
theorem ref7_chk_2 : checkColsMatchRows 7 5 ref7_cols_2 ref7_rows_2 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_2 ref7_ops_2 = true := by decide +kernel
theorem ref7_excl_2 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 2 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_2
  have heq : lv_n7_m5_7.getD 2 [] = ref7_cols_2 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_2) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_3 : List ℕ := [0, 0, 0, 0, 0, 1, 1]
private def ref7_rows_3 : List ℕ := [96, 0, 0, 0, 0]
private def ref7_ops_3 : List ℕ := [23, 0, 4, 8, 12, 16]
theorem ref7_chk_3 : checkColsMatchRows 7 5 ref7_cols_3 ref7_rows_3 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_3 ref7_ops_3 = true := by decide +kernel
theorem ref7_excl_3 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 3 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_3
  have heq : lv_n7_m5_7.getD 3 [] = ref7_cols_3 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_3) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_4 : List ℕ := [0, 0, 0, 0, 0, 1, 2]
private def ref7_rows_4 : List ℕ := [32, 64, 0, 0, 0]
private def ref7_ops_4 : List ℕ := [3, 0, 4, 8, 12, 16]
theorem ref7_chk_4 : checkColsMatchRows 7 5 ref7_cols_4 ref7_rows_4 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_4 ref7_ops_4 = true := by decide +kernel
theorem ref7_excl_4 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 4 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_4
  have heq : lv_n7_m5_7.getD 4 [] = ref7_cols_4 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_4) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_5 : List ℕ := [0, 0, 0, 0, 0, 1, 3]
private def ref7_rows_5 : List ℕ := [96, 64, 0, 0, 0]
private def ref7_ops_5 : List ℕ := [23, 0, 4, 8, 12, 16]
theorem ref7_chk_5 : checkColsMatchRows 7 5 ref7_cols_5 ref7_rows_5 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_5 ref7_ops_5 = true := by decide +kernel
theorem ref7_excl_5 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 5 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_5
  have heq : lv_n7_m5_7.getD 5 [] = ref7_cols_5 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_5) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_6 : List ℕ := [0, 0, 0, 0, 0, 1, 6]
private def ref7_rows_6 : List ℕ := [32, 64, 64, 0, 0]
private def ref7_ops_6 : List ℕ := [3, 0, 4, 8, 12, 16]
theorem ref7_chk_6 : checkColsMatchRows 7 5 ref7_cols_6 ref7_rows_6 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_6 ref7_ops_6 = true := by decide +kernel
theorem ref7_excl_6 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 6 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_6
  have heq : lv_n7_m5_7.getD 6 [] = ref7_cols_6 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_6) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_7 : List ℕ := [0, 0, 0, 0, 0, 3, 3]
private def ref7_rows_7 : List ℕ := [96, 96, 0, 0, 0]
private def ref7_ops_7 : List ℕ := [23, 0, 4, 8, 12, 16]
theorem ref7_chk_7 : checkColsMatchRows 7 5 ref7_cols_7 ref7_rows_7 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_7 ref7_ops_7 = true := by decide +kernel
theorem ref7_excl_7 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 7 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_7
  have heq : lv_n7_m5_7.getD 7 [] = ref7_cols_7 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_7) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_8 : List ℕ := [0, 0, 0, 0, 0, 3, 5]
private def ref7_rows_8 : List ℕ := [96, 32, 64, 0, 0]
private def ref7_ops_8 : List ℕ := [23, 0, 4, 8, 12, 16]
theorem ref7_chk_8 : checkColsMatchRows 7 5 ref7_cols_8 ref7_rows_8 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_8 ref7_ops_8 = true := by decide +kernel
theorem ref7_excl_8 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 8 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_8
  have heq : lv_n7_m5_7.getD 8 [] = ref7_cols_8 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_8) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_9 : List ℕ := [0, 0, 0, 0, 0, 3, 7]
private def ref7_rows_9 : List ℕ := [96, 96, 64, 0, 0]
private def ref7_ops_9 : List ℕ := [23, 0, 4, 8, 12, 16]
theorem ref7_chk_9 : checkColsMatchRows 7 5 ref7_cols_9 ref7_rows_9 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_9 ref7_ops_9 = true := by decide +kernel
theorem ref7_excl_9 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 9 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_9
  have heq : lv_n7_m5_7.getD 9 [] = ref7_cols_9 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_9) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_10 : List ℕ := [0, 0, 0, 0, 1, 1, 1]
private def ref7_rows_10 : List ℕ := [112, 0, 0, 0, 0]
private def ref7_ops_10 : List ℕ := [535, 0, 4, 8, 12, 16]
theorem ref7_chk_10 : checkColsMatchRows 7 5 ref7_cols_10 ref7_rows_10 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_10 ref7_ops_10 = true := by decide +kernel
theorem ref7_excl_10 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 10 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_10
  have heq : lv_n7_m5_7.getD 10 [] = ref7_cols_10 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_10) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_11 : List ℕ := [0, 0, 0, 0, 1, 1, 2]
private def ref7_rows_11 : List ℕ := [48, 64, 0, 0, 0]
private def ref7_ops_11 : List ℕ := [19, 0, 4, 8, 12, 16]
theorem ref7_chk_11 : checkColsMatchRows 7 5 ref7_cols_11 ref7_rows_11 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_11 ref7_ops_11 = true := by decide +kernel
theorem ref7_excl_11 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 11 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_11
  have heq : lv_n7_m5_7.getD 11 [] = ref7_cols_11 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_11) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_12 : List ℕ := [0, 0, 0, 0, 1, 1, 3]
private def ref7_rows_12 : List ℕ := [112, 64, 0, 0, 0]
private def ref7_ops_12 : List ℕ := [539, 0, 4, 8, 12, 16]
theorem ref7_chk_12 : checkColsMatchRows 7 5 ref7_cols_12 ref7_rows_12 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_12 ref7_ops_12 = true := by decide +kernel
theorem ref7_excl_12 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 12 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_12
  have heq : lv_n7_m5_7.getD 12 [] = ref7_cols_12 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_12) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_13 : List ℕ := [0, 0, 0, 0, 1, 1, 6]
private def ref7_rows_13 : List ℕ := [48, 64, 64, 0, 0]
private def ref7_ops_13 : List ℕ := [19, 0, 4, 8, 12, 16]
theorem ref7_chk_13 : checkColsMatchRows 7 5 ref7_cols_13 ref7_rows_13 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_13 ref7_ops_13 = true := by decide +kernel
theorem ref7_excl_13 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 13 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_13
  have heq : lv_n7_m5_7.getD 13 [] = ref7_cols_13 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_13) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_14 : List ℕ := [0, 0, 0, 0, 1, 2, 3]
private def ref7_rows_14 : List ℕ := [80, 96, 0, 0, 0]
private def ref7_ops_14 : List ℕ := [27, 0, 4, 8, 12, 16]
theorem ref7_chk_14 : checkColsMatchRows 7 5 ref7_cols_14 ref7_rows_14 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_14 ref7_ops_14 = true := by decide +kernel
theorem ref7_excl_14 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 14 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_14
  have heq : lv_n7_m5_7.getD 14 [] = ref7_cols_14 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_14) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_15 : List ℕ := [0, 0, 0, 0, 1, 2, 4]
private def ref7_rows_15 : List ℕ := [16, 32, 64, 0, 0]
private def ref7_ops_15 : List ℕ := [3, 0, 4, 8, 12, 16]
theorem ref7_chk_15 : checkColsMatchRows 7 5 ref7_cols_15 ref7_rows_15 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_15 ref7_ops_15 = true := by decide +kernel
theorem ref7_excl_15 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 15 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_15
  have heq : lv_n7_m5_7.getD 15 [] = ref7_cols_15 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_15) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_16 : List ℕ := [0, 0, 0, 0, 1, 2, 5]
private def ref7_rows_16 : List ℕ := [80, 32, 64, 0, 0]
private def ref7_ops_16 : List ℕ := [19, 0, 4, 8, 12, 16]
theorem ref7_chk_16 : checkColsMatchRows 7 5 ref7_cols_16 ref7_rows_16 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_16 ref7_ops_16 = true := by decide +kernel
theorem ref7_excl_16 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 16 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_16
  have heq : lv_n7_m5_7.getD 16 [] = ref7_cols_16 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_16) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_17 : List ℕ := [0, 0, 0, 0, 1, 2, 7]
private def ref7_rows_17 : List ℕ := [80, 96, 64, 0, 0]
private def ref7_ops_17 : List ℕ := [27, 0, 4, 8, 12, 16]
theorem ref7_chk_17 : checkColsMatchRows 7 5 ref7_cols_17 ref7_rows_17 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_17 ref7_ops_17 = true := by decide +kernel
theorem ref7_excl_17 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 17 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_17
  have heq : lv_n7_m5_7.getD 17 [] = ref7_cols_17 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_17) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_18 : List ℕ := [0, 0, 0, 0, 1, 3, 3]
private def ref7_rows_18 : List ℕ := [112, 96, 0, 0, 0]
private def ref7_ops_18 : List ℕ := [1015, 0, 4, 8, 12, 16]
theorem ref7_chk_18 : checkColsMatchRows 7 5 ref7_cols_18 ref7_rows_18 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_18 ref7_ops_18 = true := by decide +kernel
theorem ref7_excl_18 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 18 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_18
  have heq : lv_n7_m5_7.getD 18 [] = ref7_cols_18 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_18) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_19 : List ℕ := [0, 0, 0, 0, 1, 3, 5]
private def ref7_rows_19 : List ℕ := [112, 32, 64, 0, 0]
private def ref7_ops_19 : List ℕ := [1015, 0, 4, 8, 12, 16]
theorem ref7_chk_19 : checkColsMatchRows 7 5 ref7_cols_19 ref7_rows_19 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_19 ref7_ops_19 = true := by decide +kernel
theorem ref7_excl_19 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 19 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_19
  have heq : lv_n7_m5_7.getD 19 [] = ref7_cols_19 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_19) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_20 : List ℕ := [0, 0, 0, 0, 1, 3, 6]
private def ref7_rows_20 : List ℕ := [48, 96, 64, 0, 0]
private def ref7_ops_20 : List ℕ := [23, 0, 4, 8, 12, 16]
theorem ref7_chk_20 : checkColsMatchRows 7 5 ref7_cols_20 ref7_rows_20 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_20 ref7_ops_20 = true := by decide +kernel
theorem ref7_excl_20 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 20 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_20
  have heq : lv_n7_m5_7.getD 20 [] = ref7_cols_20 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_20) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_21 : List ℕ := [0, 0, 0, 0, 1, 3, 7]
private def ref7_rows_21 : List ℕ := [112, 96, 64, 0, 0]
private def ref7_ops_21 : List ℕ := [1015, 0, 4, 8, 12, 16]
theorem ref7_chk_21 : checkColsMatchRows 7 5 ref7_cols_21 ref7_rows_21 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_21 ref7_ops_21 = true := by decide +kernel
theorem ref7_excl_21 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 21 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_21
  have heq : lv_n7_m5_7.getD 21 [] = ref7_cols_21 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_21) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_22 : List ℕ := [0, 0, 0, 0, 1, 6, 6]
private def ref7_rows_22 : List ℕ := [16, 96, 96, 0, 0]
private def ref7_ops_22 : List ℕ := [23, 0, 4, 8, 12, 16]
theorem ref7_chk_22 : checkColsMatchRows 7 5 ref7_cols_22 ref7_rows_22 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_22 ref7_ops_22 = true := by decide +kernel
theorem ref7_excl_22 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 22 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_22
  have heq : lv_n7_m5_7.getD 22 [] = ref7_cols_22 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_22) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_23 : List ℕ := [0, 0, 0, 0, 1, 6, 7]
private def ref7_rows_23 : List ℕ := [80, 96, 96, 0, 0]
private def ref7_ops_23 : List ℕ := [27, 0, 4, 8, 12, 16]
theorem ref7_chk_23 : checkColsMatchRows 7 5 ref7_cols_23 ref7_rows_23 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_23 ref7_ops_23 = true := by decide +kernel
theorem ref7_excl_23 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 23 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_23
  have heq : lv_n7_m5_7.getD 23 [] = ref7_cols_23 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_23) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_24 : List ℕ := [0, 0, 0, 0, 1, 6, 10]
private def ref7_rows_24 : List ℕ := [16, 96, 32, 64, 0]
private def ref7_ops_24 : List ℕ := [23, 0, 4, 8, 12, 16]
theorem ref7_chk_24 : checkColsMatchRows 7 5 ref7_cols_24 ref7_rows_24 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_24 ref7_ops_24 = true := by decide +kernel
theorem ref7_excl_24 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 24 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_24
  have heq : lv_n7_m5_7.getD 24 [] = ref7_cols_24 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_24) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_25 : List ℕ := [0, 0, 0, 0, 3, 3, 3]
private def ref7_rows_25 : List ℕ := [112, 112, 0, 0, 0]
private def ref7_ops_25 : List ℕ := [535, 0, 4, 8, 12, 16]
theorem ref7_chk_25 : checkColsMatchRows 7 5 ref7_cols_25 ref7_rows_25 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_25 ref7_ops_25 = true := by decide +kernel
theorem ref7_excl_25 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 25 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_25
  have heq : lv_n7_m5_7.getD 25 [] = ref7_cols_25 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_25) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_26 : List ℕ := [0, 0, 0, 0, 3, 3, 5]
private def ref7_rows_26 : List ℕ := [112, 48, 64, 0, 0]
private def ref7_ops_26 : List ℕ := [539, 0, 4, 8, 12, 16]
theorem ref7_chk_26 : checkColsMatchRows 7 5 ref7_cols_26 ref7_rows_26 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_26 ref7_ops_26 = true := by decide +kernel
theorem ref7_excl_26 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 26 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_26
  have heq : lv_n7_m5_7.getD 26 [] = ref7_cols_26 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_26) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_27 : List ℕ := [0, 0, 0, 0, 3, 3, 7]
private def ref7_rows_27 : List ℕ := [112, 112, 64, 0, 0]
private def ref7_ops_27 : List ℕ := [539, 0, 4, 8, 12, 16]
theorem ref7_chk_27 : checkColsMatchRows 7 5 ref7_cols_27 ref7_rows_27 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_27 ref7_ops_27 = true := by decide +kernel
theorem ref7_excl_27 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 27 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_27
  have heq : lv_n7_m5_7.getD 27 [] = ref7_cols_27 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_27) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_28 : List ℕ := [0, 0, 0, 0, 3, 5, 6]
private def ref7_rows_28 : List ℕ := [48, 80, 96, 0, 0]
private def ref7_ops_28 : List ℕ := [19, 0, 4, 9, 515, 0, 4, 8, 12, 16, 12, 16]
theorem ref7_chk_28 : checkColsMatchRows 7 5 ref7_cols_28 ref7_rows_28 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_28 ref7_ops_28 = true := by decide +kernel
theorem ref7_excl_28 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 28 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_28
  have heq : lv_n7_m5_7.getD 28 [] = ref7_cols_28 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_28) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_29 : List ℕ := [0, 0, 0, 0, 3, 5, 7]
private def ref7_rows_29 : List ℕ := [112, 80, 96, 0, 0]
private def ref7_ops_29 : List ℕ := [1015, 0, 4, 8, 12, 16]
theorem ref7_chk_29 : checkColsMatchRows 7 5 ref7_cols_29 ref7_rows_29 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_29 ref7_ops_29 = true := by decide +kernel
theorem ref7_excl_29 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 29 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_29
  have heq : lv_n7_m5_7.getD 29 [] = ref7_cols_29 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_29) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_30 : List ℕ := [0, 0, 0, 0, 3, 5, 9]
private def ref7_rows_30 : List ℕ := [112, 16, 32, 64, 0]
private def ref7_ops_30 : List ℕ := [19, 1, 3, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_30 : checkColsMatchRows 7 5 ref7_cols_30 ref7_rows_30 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_30 ref7_ops_30 = true := by decide +kernel
theorem ref7_excl_30 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 30 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_30
  have heq : lv_n7_m5_7.getD 30 [] = ref7_cols_30 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_30) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_31 : List ℕ := [0, 0, 0, 0, 3, 5, 10]
private def ref7_rows_31 : List ℕ := [48, 80, 32, 64, 0]
private def ref7_ops_31 : List ℕ := [19, 0, 4, 8, 12, 16]
theorem ref7_chk_31 : checkColsMatchRows 7 5 ref7_cols_31 ref7_rows_31 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_31 ref7_ops_31 = true := by decide +kernel
theorem ref7_excl_31 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 31 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_31
  have heq : lv_n7_m5_7.getD 31 [] = ref7_cols_31 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_31) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_32 : List ℕ := [0, 0, 0, 1, 1, 1, 2]
private def ref7_rows_32 : List ℕ := [56, 64, 0, 0, 0]
private def ref7_ops_32 : List ℕ := [15, 1, 3, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_32 : checkColsMatchRows 7 5 ref7_cols_32 ref7_rows_32 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_32 ref7_ops_32 = true := by decide +kernel
theorem ref7_excl_32 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 32 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_32
  have heq : lv_n7_m5_7.getD 32 [] = ref7_cols_32 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_32) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_33 : List ℕ := [0, 0, 0, 1, 1, 1, 6]
private def ref7_rows_33 : List ℕ := [56, 64, 64, 0, 0]
private def ref7_ops_33 : List ℕ := [15, 1, 3, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_33 : checkColsMatchRows 7 5 ref7_cols_33 ref7_rows_33 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_33 ref7_ops_33 = true := by decide +kernel
theorem ref7_excl_33 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 33 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_33
  have heq : lv_n7_m5_7.getD 33 [] = ref7_cols_33 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_33) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_34 : List ℕ := [0, 0, 0, 1, 1, 2, 2]
private def ref7_rows_34 : List ℕ := [24, 96, 0, 0, 0]
private def ref7_ops_34 : List ℕ := [15, 0, 5, 259, 0, 4, 8, 12, 16, 8, 12, 16]
theorem ref7_chk_34 : checkColsMatchRows 7 5 ref7_cols_34 ref7_rows_34 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_34 ref7_ops_34 = true := by decide +kernel
theorem ref7_excl_34 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 34 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_34
  have heq : lv_n7_m5_7.getD 34 [] = ref7_cols_34 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_34) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_35 : List ℕ := [0, 0, 0, 1, 1, 2, 3]
private def ref7_rows_35 : List ℕ := [88, 96, 0, 0, 0]
private def ref7_ops_35 : List ℕ := [1523, 0, 4, 8, 12, 16]
theorem ref7_chk_35 : checkColsMatchRows 7 5 ref7_cols_35 ref7_rows_35 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_35 ref7_ops_35 = true := by decide +kernel
theorem ref7_excl_35 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 35 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_35
  have heq : lv_n7_m5_7.getD 35 [] = ref7_cols_35 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_35) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_36 : List ℕ := [0, 0, 0, 1, 1, 2, 4]
private def ref7_rows_36 : List ℕ := [24, 32, 64, 0, 0]
private def ref7_ops_36 : List ℕ := [15, 0, 4, 8, 12, 16]
theorem ref7_chk_36 : checkColsMatchRows 7 5 ref7_cols_36 ref7_rows_36 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_36 ref7_ops_36 = true := by decide +kernel
theorem ref7_excl_36 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 36 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_36
  have heq : lv_n7_m5_7.getD 36 [] = ref7_cols_36 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_36) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_37 : List ℕ := [0, 0, 0, 1, 1, 2, 5]
private def ref7_rows_37 : List ℕ := [88, 32, 64, 0, 0]
private def ref7_ops_37 : List ℕ := [15, 1, 3, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_37 : checkColsMatchRows 7 5 ref7_cols_37 ref7_rows_37 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_37 ref7_ops_37 = true := by decide +kernel
theorem ref7_excl_37 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 37 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_37
  have heq : lv_n7_m5_7.getD 37 [] = ref7_cols_37 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_37) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

public theorem ref7_range_0 (idx : ℕ) (hlo : 0 ≤ idx) (hhi : idx < 38) : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD idx []) := by
  have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 ∨ idx = 8 ∨ idx = 9 ∨ idx = 10 ∨ idx = 11 ∨ idx = 12 ∨ idx = 13 ∨ idx = 14 ∨ idx = 15 ∨ idx = 16 ∨ idx = 17 ∨ idx = 18 ∨ idx = 19 ∨ idx = 20 ∨ idx = 21 ∨ idx = 22 ∨ idx = 23 ∨ idx = 24 ∨ idx = 25 ∨ idx = 26 ∨ idx = 27 ∨ idx = 28 ∨ idx = 29 ∨ idx = 30 ∨ idx = 31 ∨ idx = 32 ∨ idx = 33 ∨ idx = 34 ∨ idx = 35 ∨ idx = 36 ∨ idx = 37 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ref7_excl_0
  · exact ref7_excl_1
  · exact ref7_excl_2
  · exact ref7_excl_3
  · exact ref7_excl_4
  · exact ref7_excl_5
  · exact ref7_excl_6
  · exact ref7_excl_7
  · exact ref7_excl_8
  · exact ref7_excl_9
  · exact ref7_excl_10
  · exact ref7_excl_11
  · exact ref7_excl_12
  · exact ref7_excl_13
  · exact ref7_excl_14
  · exact ref7_excl_15
  · exact ref7_excl_16
  · exact ref7_excl_17
  · exact ref7_excl_18
  · exact ref7_excl_19
  · exact ref7_excl_20
  · exact ref7_excl_21
  · exact ref7_excl_22
  · exact ref7_excl_23
  · exact ref7_excl_24
  · exact ref7_excl_25
  · exact ref7_excl_26
  · exact ref7_excl_27
  · exact ref7_excl_28
  · exact ref7_excl_29
  · exact ref7_excl_30
  · exact ref7_excl_31
  · exact ref7_excl_32
  · exact ref7_excl_33
  · exact ref7_excl_34
  · exact ref7_excl_35
  · exact ref7_excl_36
  · exact ref7_excl_37

end Hypercube110a
