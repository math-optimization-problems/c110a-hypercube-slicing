module
/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file ../LICENSE.
-/

public import Hypercube110a.Cert7Levels

namespace Hypercube110a

private def ref7_cols_38 : List ℕ := [0, 0, 0, 1, 1, 2, 6]
private def ref7_rows_38 : List ℕ := [24, 96, 64, 0, 0]
private def ref7_ops_38 : List ℕ := [15, 0, 5, 23, 1, 1051, 0, 4, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16]
theorem ref7_chk_38 : checkColsMatchRows 7 5 ref7_cols_38 ref7_rows_38 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_38 ref7_ops_38 = true := by decide +kernel
theorem ref7_excl_38 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 38 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_38
  have heq : lv_n7_m5_7.getD 38 [] = ref7_cols_38 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_38) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_39 : List ℕ := [0, 0, 0, 1, 1, 2, 7]
private def ref7_rows_39 : List ℕ := [88, 96, 64, 0, 0]
private def ref7_ops_39 : List ℕ := [1523, 0, 4, 8, 12, 16]
theorem ref7_chk_39 : checkColsMatchRows 7 5 ref7_cols_39 ref7_rows_39 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_39 ref7_ops_39 = true := by decide +kernel
theorem ref7_excl_39 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 39 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_39
  have heq : lv_n7_m5_7.getD 39 [] = ref7_cols_39 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_39) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_40 : List ℕ := [0, 0, 0, 1, 1, 3, 3]
private def ref7_rows_40 : List ℕ := [120, 96, 0, 0, 0]
private def ref7_ops_40 : List ℕ := [1015, 1, 1899, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_40 : checkColsMatchRows 7 5 ref7_cols_40 ref7_rows_40 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_40 ref7_ops_40 = true := by decide +kernel
theorem ref7_excl_40 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 40 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_40
  have heq : lv_n7_m5_7.getD 40 [] = ref7_cols_40 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_40) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_41 : List ℕ := [0, 0, 0, 1, 1, 3, 5]
private def ref7_rows_41 : List ℕ := [120, 32, 64, 0, 0]
private def ref7_ops_41 : List ℕ := [3, 1, 15, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_41 : checkColsMatchRows 7 5 ref7_cols_41 ref7_rows_41 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_41 ref7_ops_41 = true := by decide +kernel
theorem ref7_excl_41 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 41 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_41
  have heq : lv_n7_m5_7.getD 41 [] = ref7_cols_41 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_41) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_42 : List ℕ := [0, 0, 0, 1, 1, 3, 6]
private def ref7_rows_42 : List ℕ := [56, 96, 64, 0, 0]
private def ref7_ops_42 : List ℕ := [23, 1, 27, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_42 : checkColsMatchRows 7 5 ref7_cols_42 ref7_rows_42 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_42 ref7_ops_42 = true := by decide +kernel
theorem ref7_excl_42 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 42 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_42
  have heq : lv_n7_m5_7.getD 42 [] = ref7_cols_42 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_42) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_43 : List ℕ := [0, 0, 0, 1, 1, 3, 7]
private def ref7_rows_43 : List ℕ := [120, 96, 64, 0, 0]
private def ref7_ops_43 : List ℕ := [1015, 1, 1899, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_43 : checkColsMatchRows 7 5 ref7_cols_43 ref7_rows_43 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_43 ref7_ops_43 = true := by decide +kernel
theorem ref7_excl_43 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 43 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_43
  have heq : lv_n7_m5_7.getD 43 [] = ref7_cols_43 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_43) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_44 : List ℕ := [0, 0, 0, 1, 1, 6, 6]
private def ref7_rows_44 : List ℕ := [24, 96, 96, 0, 0]
private def ref7_ops_44 : List ℕ := [23, 1, 1027, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_44 : checkColsMatchRows 7 5 ref7_cols_44 ref7_rows_44 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_44 ref7_ops_44 = true := by decide +kernel
theorem ref7_excl_44 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 44 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_44
  have heq : lv_n7_m5_7.getD 44 [] = ref7_cols_44 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_44) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_45 : List ℕ := [0, 0, 0, 1, 1, 6, 7]
private def ref7_rows_45 : List ℕ := [88, 96, 96, 0, 0]
private def ref7_ops_45 : List ℕ := [1523, 0, 4, 8, 12, 16]
theorem ref7_chk_45 : checkColsMatchRows 7 5 ref7_cols_45 ref7_rows_45 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_45 ref7_ops_45 = true := by decide +kernel
theorem ref7_excl_45 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 45 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_45
  have heq : lv_n7_m5_7.getD 45 [] = ref7_cols_45 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_45) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_46 : List ℕ := [0, 0, 0, 1, 1, 6, 10]
private def ref7_rows_46 : List ℕ := [24, 96, 32, 64, 0]
private def ref7_ops_46 : List ℕ := [15, 0, 5, 23, 1, 1051, 0, 4, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16]
theorem ref7_chk_46 : checkColsMatchRows 7 5 ref7_cols_46 ref7_rows_46 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_46 ref7_ops_46 = true := by decide +kernel
theorem ref7_excl_46 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 46 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_46
  have heq : lv_n7_m5_7.getD 46 [] = ref7_cols_46 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_46) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_47 : List ℕ := [0, 0, 0, 1, 2, 3, 3]
private def ref7_rows_47 : List ℕ := [104, 112, 0, 0, 0]
private def ref7_ops_47 : List ℕ := [1015, 0, 4, 8, 12, 16]
theorem ref7_chk_47 : checkColsMatchRows 7 5 ref7_cols_47 ref7_rows_47 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_47 ref7_ops_47 = true := by decide +kernel
theorem ref7_excl_47 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 47 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_47
  have heq : lv_n7_m5_7.getD 47 [] = ref7_cols_47 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_47) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_48 : List ℕ := [0, 0, 0, 1, 2, 3, 4]
private def ref7_rows_48 : List ℕ := [40, 48, 64, 0, 0]
private def ref7_ops_48 : List ℕ := [23, 0, 4, 8, 12, 16]
theorem ref7_chk_48 : checkColsMatchRows 7 5 ref7_cols_48 ref7_rows_48 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_48 ref7_ops_48 = true := by decide +kernel
theorem ref7_excl_48 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 48 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_48
  have heq : lv_n7_m5_7.getD 48 [] = ref7_cols_48 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_48) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_49 : List ℕ := [0, 0, 0, 1, 2, 3, 5]
private def ref7_rows_49 : List ℕ := [104, 48, 64, 0, 0]
private def ref7_ops_49 : List ℕ := [1019, 0, 4, 8, 12, 16]
theorem ref7_chk_49 : checkColsMatchRows 7 5 ref7_cols_49 ref7_rows_49 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_49 ref7_ops_49 = true := by decide +kernel
theorem ref7_excl_49 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 49 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_49
  have heq : lv_n7_m5_7.getD 49 [] = ref7_cols_49 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_49) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_50 : List ℕ := [0, 0, 0, 1, 2, 3, 7]
private def ref7_rows_50 : List ℕ := [104, 112, 64, 0, 0]
private def ref7_ops_50 : List ℕ := [1015, 0, 4, 8, 12, 16]
theorem ref7_chk_50 : checkColsMatchRows 7 5 ref7_cols_50 ref7_rows_50 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_50 ref7_ops_50 = true := by decide +kernel
theorem ref7_excl_50 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 50 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_50
  have heq : lv_n7_m5_7.getD 50 [] = ref7_cols_50 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_50) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_51 : List ℕ := [0, 0, 0, 1, 2, 4, 7]
private def ref7_rows_51 : List ℕ := [72, 80, 96, 0, 0]
private def ref7_ops_51 : List ℕ := [27, 0, 4, 8, 12, 16]
theorem ref7_chk_51 : checkColsMatchRows 7 5 ref7_cols_51 ref7_rows_51 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_51 ref7_ops_51 = true := by decide +kernel
theorem ref7_excl_51 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 51 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_51
  have heq : lv_n7_m5_7.getD 51 [] = ref7_cols_51 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_51) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_52 : List ℕ := [0, 0, 0, 1, 2, 4, 8]
private def ref7_rows_52 : List ℕ := [8, 16, 32, 64, 0]
private def ref7_ops_52 : List ℕ := [3, 0, 4, 8, 12, 16]
theorem ref7_chk_52 : checkColsMatchRows 7 5 ref7_cols_52 ref7_rows_52 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_52 ref7_ops_52 = true := by decide +kernel
theorem ref7_excl_52 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 52 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_52
  have heq : lv_n7_m5_7.getD 52 [] = ref7_cols_52 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_52) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_53 : List ℕ := [0, 0, 0, 1, 2, 4, 9]
private def ref7_rows_53 : List ℕ := [72, 16, 32, 64, 0]
private def ref7_ops_53 : List ℕ := [15, 0, 4, 8, 12, 16]
theorem ref7_chk_53 : checkColsMatchRows 7 5 ref7_cols_53 ref7_rows_53 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_53 ref7_ops_53 = true := by decide +kernel
theorem ref7_excl_53 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 53 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_53
  have heq : lv_n7_m5_7.getD 53 [] = ref7_cols_53 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_53) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_54 : List ℕ := [0, 0, 0, 1, 2, 5, 5]
private def ref7_rows_54 : List ℕ := [104, 16, 96, 0, 0]
private def ref7_ops_54 : List ℕ := [23, 1, 3, 0, 4, 9, 51, 0, 4, 8, 12, 16, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_54 : checkColsMatchRows 7 5 ref7_cols_54 ref7_rows_54 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_54 ref7_ops_54 = true := by decide +kernel
theorem ref7_excl_54 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 54 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_54
  have heq : lv_n7_m5_7.getD 54 [] = ref7_cols_54 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_54) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_55 : List ℕ := [0, 0, 0, 1, 2, 5, 6]
private def ref7_rows_55 : List ℕ := [40, 80, 96, 0, 0]
private def ref7_ops_55 : List ℕ := [23, 0, 5, 1027, 0, 4, 8, 12, 16, 8, 12, 16]
theorem ref7_chk_55 : checkColsMatchRows 7 5 ref7_cols_55 ref7_rows_55 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_55 ref7_ops_55 = true := by decide +kernel
theorem ref7_excl_55 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 55 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_55
  have heq : lv_n7_m5_7.getD 55 [] = ref7_cols_55 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_55) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_56 : List ℕ := [0, 0, 0, 1, 2, 5, 7]
private def ref7_rows_56 : List ℕ := [104, 80, 96, 0, 0]
private def ref7_ops_56 : List ℕ := [1015, 0, 4, 8, 12, 16]
theorem ref7_chk_56 : checkColsMatchRows 7 5 ref7_cols_56 ref7_rows_56 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_56 ref7_ops_56 = true := by decide +kernel
theorem ref7_excl_56 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 56 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_56
  have heq : lv_n7_m5_7.getD 56 [] = ref7_cols_56 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_56) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_57 : List ℕ := [0, 0, 0, 1, 2, 5, 9]
private def ref7_rows_57 : List ℕ := [104, 16, 32, 64, 0]
private def ref7_ops_57 : List ℕ := [15, 1, 3, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_57 : checkColsMatchRows 7 5 ref7_cols_57 ref7_rows_57 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_57 ref7_ops_57 = true := by decide +kernel
theorem ref7_excl_57 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 57 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_57
  have heq : lv_n7_m5_7.getD 57 [] = ref7_cols_57 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_57) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_58 : List ℕ := [0, 0, 0, 1, 2, 5, 10]
private def ref7_rows_58 : List ℕ := [40, 80, 32, 64, 0]
private def ref7_ops_58 : List ℕ := [15, 0, 5, 19, 1, 279, 0, 4, 8, 13, 539, 0, 4, 9, 1015, 1, 1019, 0, 5, 1283, 0, 4, 8, 12, 17, 1319, 0, 4, 9, 1387, 0, 4, 8, 12, 16, 12, 16, 8, 12, 16, 4, 8, 12, 16, 12, 16, 16, 4, 8, 12, 16, 8, 12, 16]
theorem ref7_chk_58 : checkColsMatchRows 7 5 ref7_cols_58 ref7_rows_58 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_58 ref7_ops_58 = true := by decide +kernel
theorem ref7_excl_58 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 58 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_58
  have heq : lv_n7_m5_7.getD 58 [] = ref7_cols_58 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_58) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_59 : List ℕ := [0, 0, 0, 1, 2, 5, 11]
private def ref7_rows_59 : List ℕ := [104, 80, 32, 64, 0]
private def ref7_ops_59 : List ℕ := [1015, 0, 4, 8, 12, 16]
theorem ref7_chk_59 : checkColsMatchRows 7 5 ref7_cols_59 ref7_rows_59 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_59 ref7_ops_59 = true := by decide +kernel
theorem ref7_excl_59 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 59 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_59
  have heq : lv_n7_m5_7.getD 59 [] = ref7_cols_59 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_59) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_60 : List ℕ := [0, 0, 0, 1, 2, 7, 7]
private def ref7_rows_60 : List ℕ := [104, 112, 96, 0, 0]
private def ref7_ops_60 : List ℕ := [1015, 0, 4, 8, 12, 16]
theorem ref7_chk_60 : checkColsMatchRows 7 5 ref7_cols_60 ref7_rows_60 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_60 ref7_ops_60 = true := by decide +kernel
theorem ref7_excl_60 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 60 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_60
  have heq : lv_n7_m5_7.getD 60 [] = ref7_cols_60 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_60) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_61 : List ℕ := [0, 0, 0, 1, 2, 7, 11]
private def ref7_rows_61 : List ℕ := [104, 112, 32, 64, 0]
private def ref7_ops_61 : List ℕ := [1015, 0, 4, 8, 12, 16]
theorem ref7_chk_61 : checkColsMatchRows 7 5 ref7_cols_61 ref7_rows_61 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_61 ref7_ops_61 = true := by decide +kernel
theorem ref7_excl_61 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 61 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_61
  have heq : lv_n7_m5_7.getD 61 [] = ref7_cols_61 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_61) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_62 : List ℕ := [0, 0, 0, 1, 3, 3, 3]
private def ref7_rows_62 : List ℕ := [120, 112, 0, 0, 0]
private def ref7_ops_62 : List ℕ := [39, 0, 5, 3, 1, 19, 0, 4, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16]
theorem ref7_chk_62 : checkColsMatchRows 7 5 ref7_cols_62 ref7_rows_62 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_62 ref7_ops_62 = true := by decide +kernel
theorem ref7_excl_62 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 62 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_62
  have heq : lv_n7_m5_7.getD 62 [] = ref7_cols_62 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_62) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_63 : List ℕ := [0, 0, 0, 1, 3, 3, 5]
private def ref7_rows_63 : List ℕ := [120, 48, 64, 0, 0]
private def ref7_ops_63 : List ℕ := [539, 1, 19, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_63 : checkColsMatchRows 7 5 ref7_cols_63 ref7_rows_63 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_63 ref7_ops_63 = true := by decide +kernel
theorem ref7_excl_63 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 63 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_63
  have heq : lv_n7_m5_7.getD 63 [] = ref7_cols_63 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_63) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_64 : List ℕ := [0, 0, 0, 1, 3, 3, 6]
private def ref7_rows_64 : List ℕ := [56, 112, 64, 0, 0]
private def ref7_ops_64 : List ℕ := [535, 0, 4, 9, 539, 1, 2067, 0, 4, 8, 12, 16, 4, 8, 12, 16, 12, 16]
theorem ref7_chk_64 : checkColsMatchRows 7 5 ref7_cols_64 ref7_rows_64 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_64 ref7_ops_64 = true := by decide +kernel
theorem ref7_excl_64 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 64 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_64
  have heq : lv_n7_m5_7.getD 64 [] = ref7_cols_64 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_64) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_65 : List ℕ := [0, 0, 0, 1, 3, 3, 7]
private def ref7_rows_65 : List ℕ := [120, 112, 64, 0, 0]
private def ref7_ops_65 : List ℕ := [539, 1, 19, 0, 5, 3, 0, 4, 8, 12, 16, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_65 : checkColsMatchRows 7 5 ref7_cols_65 ref7_rows_65 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_65 ref7_ops_65 = true := by decide +kernel
theorem ref7_excl_65 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 65 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_65
  have heq : lv_n7_m5_7.getD 65 [] = ref7_cols_65 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_65) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_66 : List ℕ := [0, 0, 0, 1, 3, 5, 6]
private def ref7_rows_66 : List ℕ := [56, 80, 96, 0, 0]
private def ref7_ops_66 : List ℕ := [535, 0, 4, 9, 527, 0, 4, 8, 12, 16, 12, 16]
theorem ref7_chk_66 : checkColsMatchRows 7 5 ref7_cols_66 ref7_rows_66 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_66 ref7_ops_66 = true := by decide +kernel
theorem ref7_excl_66 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 66 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_66
  have heq : lv_n7_m5_7.getD 66 [] = ref7_cols_66 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_66) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_67 : List ℕ := [0, 0, 0, 1, 3, 5, 7]
private def ref7_rows_67 : List ℕ := [120, 80, 96, 0, 0]
private def ref7_ops_67 : List ℕ := [1015, 1, 1899, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_67 : checkColsMatchRows 7 5 ref7_cols_67 ref7_rows_67 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_67 ref7_ops_67 = true := by decide +kernel
theorem ref7_excl_67 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 67 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_67
  have heq : lv_n7_m5_7.getD 67 [] = ref7_cols_67 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_67) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_68 : List ℕ := [0, 0, 0, 1, 3, 5, 9]
private def ref7_rows_68 : List ℕ := [120, 16, 32, 64, 0]
private def ref7_ops_68 : List ℕ := [3, 1, 15, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_68 : checkColsMatchRows 7 5 ref7_cols_68 ref7_rows_68 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_68 ref7_ops_68 = true := by decide +kernel
theorem ref7_excl_68 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 68 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_68
  have heq : lv_n7_m5_7.getD 68 [] = ref7_cols_68 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_68) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_69 : List ℕ := [0, 0, 0, 1, 3, 5, 10]
private def ref7_rows_69 : List ℕ := [56, 80, 32, 64, 0]
private def ref7_ops_69 : List ℕ := [19, 1, 27, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_69 : checkColsMatchRows 7 5 ref7_cols_69 ref7_rows_69 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_69 ref7_ops_69 = true := by decide +kernel
theorem ref7_excl_69 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 69 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_69
  have heq : lv_n7_m5_7.getD 69 [] = ref7_cols_69 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_69) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_70 : List ℕ := [0, 0, 0, 1, 3, 6, 6]
private def ref7_rows_70 : List ℕ := [24, 112, 96, 0, 0]
private def ref7_ops_70 : List ℕ := [535, 0, 4, 9, 515, 0, 5, 1043, 1, 1051, 0, 4, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16, 12, 16]
theorem ref7_chk_70 : checkColsMatchRows 7 5 ref7_cols_70 ref7_rows_70 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_70 ref7_ops_70 = true := by decide +kernel
theorem ref7_excl_70 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 70 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_70
  have heq : lv_n7_m5_7.getD 70 [] = ref7_cols_70 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_70) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_71 : List ℕ := [0, 0, 0, 1, 3, 6, 7]
private def ref7_rows_71 : List ℕ := [88, 112, 96, 0, 0]
private def ref7_ops_71 : List ℕ := [1523, 0, 4, 8, 12, 16]
theorem ref7_chk_71 : checkColsMatchRows 7 5 ref7_cols_71 ref7_rows_71 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_71 ref7_ops_71 = true := by decide +kernel
theorem ref7_excl_71 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 71 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_71
  have heq : lv_n7_m5_7.getD 71 [] = ref7_cols_71 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_71) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_72 : List ℕ := [0, 0, 0, 1, 3, 6, 10]
private def ref7_rows_72 : List ℕ := [24, 112, 32, 64, 0]
private def ref7_ops_72 : List ℕ := [19, 0, 5, 15, 0, 4, 8, 12, 16, 8, 12, 16]
theorem ref7_chk_72 : checkColsMatchRows 7 5 ref7_cols_72 ref7_rows_72 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_72 ref7_ops_72 = true := by decide +kernel
theorem ref7_excl_72 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 72 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_72
  have heq : lv_n7_m5_7.getD 72 [] = ref7_cols_72 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_72) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_73 : List ℕ := [0, 0, 0, 1, 3, 6, 11]
private def ref7_rows_73 : List ℕ := [88, 112, 32, 64, 0]
private def ref7_ops_73 : List ℕ := [539, 0, 4, 9, 1015, 1, 1019, 0, 4, 8, 12, 16, 4, 8, 12, 16, 12, 16]
theorem ref7_chk_73 : checkColsMatchRows 7 5 ref7_cols_73 ref7_rows_73 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_73 ref7_ops_73 = true := by decide +kernel
theorem ref7_excl_73 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 73 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_73
  have heq : lv_n7_m5_7.getD 73 [] = ref7_cols_73 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_73) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_74 : List ℕ := [0, 0, 0, 1, 3, 7, 7]
private def ref7_rows_74 : List ℕ := [120, 112, 96, 0, 0]
private def ref7_ops_74 : List ℕ := [1015, 1, 1043, 1, 23, 0, 5, 3, 0, 4, 9, 39, 0, 4, 8, 12, 16, 12, 16, 8, 12, 16, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_74 : checkColsMatchRows 7 5 ref7_cols_74 ref7_rows_74 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_74 ref7_ops_74 = true := by decide +kernel
theorem ref7_excl_74 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 74 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_74
  have heq : lv_n7_m5_7.getD 74 [] = ref7_cols_74 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_74) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_75 : List ℕ := [0, 0, 0, 1, 3, 7, 11]
private def ref7_rows_75 : List ℕ := [120, 112, 32, 64, 0]
private def ref7_ops_75 : List ℕ := [499, 0, 4, 8, 12, 17, 1015, 1, 1051, 1, 23, 0, 5, 3, 0, 4, 8, 12, 16, 8, 12, 16, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_75 : checkColsMatchRows 7 5 ref7_cols_75 ref7_rows_75 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_75 ref7_ops_75 = true := by decide +kernel
theorem ref7_excl_75 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 75 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_75
  have heq : lv_n7_m5_7.getD 75 [] = ref7_cols_75 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_75) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

public theorem ref7_range_1 (idx : ℕ) (hlo : 38 ≤ idx) (hhi : idx < 76) : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD idx []) := by
  have hcases : idx = 38 ∨ idx = 39 ∨ idx = 40 ∨ idx = 41 ∨ idx = 42 ∨ idx = 43 ∨ idx = 44 ∨ idx = 45 ∨ idx = 46 ∨ idx = 47 ∨ idx = 48 ∨ idx = 49 ∨ idx = 50 ∨ idx = 51 ∨ idx = 52 ∨ idx = 53 ∨ idx = 54 ∨ idx = 55 ∨ idx = 56 ∨ idx = 57 ∨ idx = 58 ∨ idx = 59 ∨ idx = 60 ∨ idx = 61 ∨ idx = 62 ∨ idx = 63 ∨ idx = 64 ∨ idx = 65 ∨ idx = 66 ∨ idx = 67 ∨ idx = 68 ∨ idx = 69 ∨ idx = 70 ∨ idx = 71 ∨ idx = 72 ∨ idx = 73 ∨ idx = 74 ∨ idx = 75 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ref7_excl_38
  · exact ref7_excl_39
  · exact ref7_excl_40
  · exact ref7_excl_41
  · exact ref7_excl_42
  · exact ref7_excl_43
  · exact ref7_excl_44
  · exact ref7_excl_45
  · exact ref7_excl_46
  · exact ref7_excl_47
  · exact ref7_excl_48
  · exact ref7_excl_49
  · exact ref7_excl_50
  · exact ref7_excl_51
  · exact ref7_excl_52
  · exact ref7_excl_53
  · exact ref7_excl_54
  · exact ref7_excl_55
  · exact ref7_excl_56
  · exact ref7_excl_57
  · exact ref7_excl_58
  · exact ref7_excl_59
  · exact ref7_excl_60
  · exact ref7_excl_61
  · exact ref7_excl_62
  · exact ref7_excl_63
  · exact ref7_excl_64
  · exact ref7_excl_65
  · exact ref7_excl_66
  · exact ref7_excl_67
  · exact ref7_excl_68
  · exact ref7_excl_69
  · exact ref7_excl_70
  · exact ref7_excl_71
  · exact ref7_excl_72
  · exact ref7_excl_73
  · exact ref7_excl_74
  · exact ref7_excl_75

end Hypercube110a
