module
/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file ../LICENSE.
-/

public import Hypercube110a.Cert7Levels

namespace Hypercube110a

private def ref7_cols_76 : List ℕ := [0, 0, 0, 1, 6, 6, 6]
private def ref7_rows_76 : List ℕ := [8, 112, 112, 0, 0]
private def ref7_ops_76 : List ℕ := [535, 1, 1015, 1, 539, 1, 1051, 1, 1523, 1, 2547, 1, 19, 0, 5, 47, 0, 4, 9, 3, 0, 4, 8, 12, 16, 12, 16, 9, 47, 0, 5, 3, 0, 4, 8, 12, 16, 8, 12, 16, 12, 16, 4, 8, 12, 16, 4, 8, 12, 16, 4, 8, 12, 16, 4, 8, 12, 16, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_76 : checkColsMatchRows 7 5 ref7_cols_76 ref7_rows_76 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_76 ref7_ops_76 = true := by decide +kernel
theorem ref7_excl_76 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 76 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_76
  have heq : lv_n7_m5_7.getD 76 [] = ref7_cols_76 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_76) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_77 : List ℕ := [0, 0, 0, 1, 6, 6, 7]
private def ref7_rows_77 : List ℕ := [72, 112, 112, 0, 0]
private def ref7_ops_77 : List ℕ := [1015, 0, 4, 8, 12, 16]
theorem ref7_chk_77 : checkColsMatchRows 7 5 ref7_cols_77 ref7_rows_77 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_77 ref7_ops_77 = true := by decide +kernel
theorem ref7_excl_77 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 77 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_77
  have heq : lv_n7_m5_7.getD 77 [] = ref7_cols_77 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_77) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_78 : List ℕ := [0, 0, 0, 1, 6, 6, 10]
private def ref7_rows_78 : List ℕ := [8, 112, 48, 64, 0]
private def ref7_ops_78 : List ℕ := [19, 0, 5, 3, 0, 4, 9, 47, 0, 4, 8, 13, 295, 0, 4, 8, 12, 17, 363, 1, 499, 0, 4, 8, 12, 16, 4, 8, 12, 16, 16, 12, 16, 8, 12, 16]
theorem ref7_chk_78 : checkColsMatchRows 7 5 ref7_cols_78 ref7_rows_78 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_78 ref7_ops_78 = true := by decide +kernel
theorem ref7_excl_78 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 78 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_78
  have heq : lv_n7_m5_7.getD 78 [] = ref7_cols_78 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_78) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_79 : List ℕ := [0, 0, 0, 1, 6, 7, 10]
private def ref7_rows_79 : List ℕ := [40, 112, 48, 64, 0]
private def ref7_ops_79 : List ℕ := [1019, 0, 4, 8, 12, 16]
theorem ref7_chk_79 : checkColsMatchRows 7 5 ref7_cols_79 ref7_rows_79 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_79 ref7_ops_79 = true := by decide +kernel
theorem ref7_excl_79 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 79 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_79
  have heq : lv_n7_m5_7.getD 79 [] = ref7_cols_79 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_79) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_80 : List ℕ := [0, 0, 0, 1, 6, 10, 12]
private def ref7_rows_80 : List ℕ := [8, 48, 80, 96, 0]
private def ref7_ops_80 : List ℕ := [19, 0, 4, 8, 13, 527, 0, 4, 8, 12, 16, 16]
theorem ref7_chk_80 : checkColsMatchRows 7 5 ref7_cols_80 ref7_rows_80 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_80 ref7_ops_80 = true := by decide +kernel
theorem ref7_excl_80 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 80 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_80
  have heq : lv_n7_m5_7.getD 80 [] = ref7_cols_80 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_80) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_81 : List ℕ := [0, 0, 0, 1, 6, 10, 13]
private def ref7_rows_81 : List ℕ := [72, 48, 80, 96, 0]
private def ref7_ops_81 : List ℕ := [27, 0, 5, 2051, 0, 4, 8, 12, 16, 8, 12, 16]
theorem ref7_chk_81 : checkColsMatchRows 7 5 ref7_cols_81 ref7_rows_81 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_81 ref7_ops_81 = true := by decide +kernel
theorem ref7_excl_81 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 81 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_81
  have heq : lv_n7_m5_7.getD 81 [] = ref7_cols_81 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_81) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_82 : List ℕ := [0, 0, 0, 3, 3, 3, 5]
private def ref7_rows_82 : List ℕ := [120, 56, 64, 0, 0]
private def ref7_ops_82 : List ℕ := [39, 0, 5, 3, 1, 15, 0, 4, 8, 12, 16, 4, 8, 12, 16, 9, 59, 1, 2051, 0, 5, 2063, 0, 4, 8, 12, 16, 8, 12, 16, 5, 3, 1, 15, 0, 4, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16, 12, 16]
theorem ref7_chk_82 : checkColsMatchRows 7 5 ref7_cols_82 ref7_rows_82 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_82 ref7_ops_82 = true := by decide +kernel
theorem ref7_excl_82 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 82 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_82
  have heq : lv_n7_m5_7.getD 82 [] = ref7_cols_82 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_82) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_83 : List ℕ := [0, 0, 0, 3, 3, 5, 5]
private def ref7_rows_83 : List ℕ := [120, 24, 96, 0, 0]
private def ref7_ops_83 : List ℕ := [279, 1, 15, 0, 4, 9, 259, 0, 4, 8, 12, 16, 12, 16, 4, 9, 275, 1, 259, 0, 4, 8, 12, 16, 4, 8, 12, 16, 12, 16]
theorem ref7_chk_83 : checkColsMatchRows 7 5 ref7_cols_83 ref7_rows_83 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_83 ref7_ops_83 = true := by decide +kernel
theorem ref7_excl_83 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 83 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_83
  have heq : lv_n7_m5_7.getD 83 [] = ref7_cols_83 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_83) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_84 : List ℕ := [0, 0, 0, 3, 3, 5, 6]
private def ref7_rows_84 : List ℕ := [56, 88, 96, 0, 0]
private def ref7_ops_84 : List ℕ := [275, 0, 4, 279, 0, 5, 1039, 0, 4, 8, 12, 16, 8, 12, 16, 12, 16]
theorem ref7_chk_84 : checkColsMatchRows 7 5 ref7_cols_84 ref7_rows_84 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_84 ref7_ops_84 = true := by decide +kernel
theorem ref7_excl_84 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 84 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_84
  have heq : lv_n7_m5_7.getD 84 [] = ref7_cols_84 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_84) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_85 : List ℕ := [0, 0, 0, 3, 3, 5, 7]
private def ref7_rows_85 : List ℕ := [120, 88, 96, 0, 0]
private def ref7_ops_85 : List ℕ := [1523, 1, 1899, 0, 5, 1915, 0, 4, 9, 3879, 0, 4, 8, 12, 16, 12, 16, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_85 : checkColsMatchRows 7 5 ref7_cols_85 ref7_rows_85 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_85 ref7_ops_85 = true := by decide +kernel
theorem ref7_excl_85 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 85 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_85
  have heq : lv_n7_m5_7.getD 85 [] = ref7_cols_85 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_85) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_86 : List ℕ := [0, 0, 0, 3, 3, 5, 9]
private def ref7_rows_86 : List ℕ := [120, 24, 32, 64, 0]
private def ref7_ops_86 : List ℕ := [15, 3, 0, 5, 279, 0, 4, 8, 13, 283, 0, 4, 9, 1299, 0, 4, 8, 12, 17, 1795, 0, 4, 9, 7, 0, 5, 1799, 0, 4, 9, 2323, 0, 4, 8, 12, 17, 2819, 0, 4, 8, 13, 1851, 0, 5, 3879, 0, 4, 8, 12, 16, 8, 12, 16, 16, 12, 16, 8, 12, 16, 12, 16, 12, 16, 16, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_86 : checkColsMatchRows 7 5 ref7_cols_86 ref7_rows_86 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_86 ref7_ops_86 = true := by decide +kernel
theorem ref7_excl_86 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 86 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_86
  have heq : lv_n7_m5_7.getD 86 [] = ref7_cols_86 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_86) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_87 : List ℕ := [0, 0, 0, 3, 3, 5, 10]
private def ref7_rows_87 : List ℕ := [56, 88, 32, 64, 0]
private def ref7_ops_87 : List ℕ := [15, 1, 27, 0, 5, 3, 0, 4, 8, 12, 16, 8, 12, 16, 5, 23, 1, 3, 0, 4, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16]
theorem ref7_chk_87 : checkColsMatchRows 7 5 ref7_cols_87 ref7_rows_87 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_87 ref7_ops_87 = true := by decide +kernel
theorem ref7_excl_87 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 87 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_87
  have heq : lv_n7_m5_7.getD 87 [] = ref7_cols_87 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_87) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_88 : List ℕ := [0, 0, 0, 3, 3, 5, 11]
private def ref7_rows_88 : List ℕ := [120, 88, 32, 64, 0]
private def ref7_ops_88 : List ℕ := [283, 1, 15, 0, 5, 3, 0, 4, 8, 12, 16, 8, 12, 16, 4, 9, 2323, 0, 4, 8, 12, 17, 2819, 0, 4, 8, 13, 2855, 1, 2871, 0, 4, 9, 2923, 0, 5, 1019, 0, 4, 8, 12, 16, 8, 12, 16, 12, 16, 4, 8, 12, 16, 16, 12, 16]
theorem ref7_chk_88 : checkColsMatchRows 7 5 ref7_cols_88 ref7_rows_88 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_88 ref7_ops_88 = true := by decide +kernel
theorem ref7_excl_88 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 88 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_88
  have heq : lv_n7_m5_7.getD 88 [] = ref7_cols_88 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_88) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_89 : List ℕ := [0, 0, 0, 3, 3, 7, 7]
private def ref7_rows_89 : List ℕ := [120, 120, 96, 0, 0]
private def ref7_ops_89 : List ℕ := [39, 0, 4, 75, 0, 4, 131, 0, 4, 3879, 0, 4, 3915, 0, 4, 3971, 0, 4, 3, 1, 1039, 0, 5, 23, 0, 4, 8, 12, 16, 8, 12, 16, 5, 1039, 1, 23, 0, 4, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16, 12, 16, 12, 16, 12, 16, 12, 16, 12, 16, 12, 16]
theorem ref7_chk_89 : checkColsMatchRows 7 5 ref7_cols_89 ref7_rows_89 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_89 ref7_ops_89 = true := by decide +kernel
theorem ref7_excl_89 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 89 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_89
  have heq : lv_n7_m5_7.getD 89 [] = ref7_cols_89 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_89) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_90 : List ℕ := [0, 0, 0, 3, 3, 7, 11]
private def ref7_rows_90 : List ℕ := [120, 120, 32, 64, 0]
private def ref7_ops_90 : List ℕ := [499, 0, 4, 8, 12, 17, 3087, 0, 4, 8, 12, 17, 751, 0, 4, 8, 12, 17, 3091, 0, 4, 8, 12, 17, 3, 1, 1051, 0, 5, 23, 0, 4, 8, 12, 16, 8, 12, 16, 5, 1051, 1, 23, 0, 4, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16]
theorem ref7_chk_90 : checkColsMatchRows 7 5 ref7_cols_90 ref7_rows_90 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_90 ref7_ops_90 = true := by decide +kernel
theorem ref7_excl_90 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 90 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_90
  have heq : lv_n7_m5_7.getD 90 [] = ref7_cols_90 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_90) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_91 : List ℕ := [0, 0, 0, 3, 5, 6, 7]
private def ref7_rows_91 : List ℕ := [88, 104, 112, 0, 0]
private def ref7_ops_91 : List ℕ := [1015, 1, 1019, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_91 : checkColsMatchRows 7 5 ref7_cols_91 ref7_rows_91 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_91 ref7_ops_91 = true := by decide +kernel
theorem ref7_excl_91 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 91 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_91
  have heq : lv_n7_m5_7.getD 91 [] = ref7_cols_91 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_91) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_92 : List ℕ := [0, 0, 0, 3, 5, 6, 9]
private def ref7_rows_92 : List ℕ := [88, 40, 48, 64, 0]
private def ref7_ops_92 : List ℕ := [23, 15, 0, 4, 9, 283, 0, 4, 8, 12, 16, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_92 : checkColsMatchRows 7 5 ref7_cols_92 ref7_rows_92 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_92 ref7_ops_92 = true := by decide +kernel
theorem ref7_excl_92 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 92 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_92
  have heq : lv_n7_m5_7.getD 92 [] = ref7_cols_92 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_92) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_93 : List ℕ := [0, 0, 0, 3, 5, 7, 9]
private def ref7_rows_93 : List ℕ := [120, 40, 48, 64, 0]
private def ref7_ops_93 : List ℕ := [1019, 1, 3063, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_93 : checkColsMatchRows 7 5 ref7_cols_93 ref7_rows_93 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_93 ref7_ops_93 = true := by decide +kernel
theorem ref7_excl_93 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 93 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_93
  have heq : lv_n7_m5_7.getD 93 [] = ref7_cols_93 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_93) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_94 : List ℕ := [0, 0, 0, 3, 5, 7, 10]
private def ref7_rows_94 : List ℕ := [56, 104, 48, 64, 0]
private def ref7_ops_94 : List ℕ := [1019, 1, 1015, 0, 4, 9, 1039, 0, 4, 8, 13, 1051, 1, 1299, 0, 4, 8, 12, 17, 1795, 0, 5, 1831, 0, 4, 8, 12, 16, 8, 12, 16, 4, 8, 12, 16, 16, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_94 : checkColsMatchRows 7 5 ref7_cols_94 ref7_rows_94 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_94 ref7_ops_94 = true := by decide +kernel
theorem ref7_excl_94 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 94 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_94
  have heq : lv_n7_m5_7.getD 94 [] = ref7_cols_94 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_94) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_95 : List ℕ := [0, 0, 0, 3, 5, 9, 14]
private def ref7_rows_95 : List ℕ := [56, 72, 80, 96, 0]
private def ref7_ops_95 : List ℕ := [1899, 1, 1015, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_95 : checkColsMatchRows 7 5 ref7_cols_95 ref7_rows_95 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_95 ref7_ops_95 = true := by decide +kernel
theorem ref7_excl_95 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 95 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_95
  have heq : lv_n7_m5_7.getD 95 [] = ref7_cols_95 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_95) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_96 : List ℕ := [0, 0, 0, 3, 5, 10, 12]
private def ref7_rows_96 : List ℕ := [24, 40, 80, 96, 0]
private def ref7_ops_96 : List ℕ := [15, 0, 4, 9, 279, 0, 4, 8, 13, 259, 0, 4, 8, 12, 16, 16, 13, 275, 0, 4, 9, 259, 0, 4, 8, 12, 16, 12, 16, 16]
theorem ref7_chk_96 : checkColsMatchRows 7 5 ref7_cols_96 ref7_rows_96 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_96 ref7_ops_96 = true := by decide +kernel
theorem ref7_excl_96 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 96 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_96
  have heq : lv_n7_m5_7.getD 96 [] = ref7_cols_96 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_96) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_97 : List ℕ := [0, 0, 1, 1, 2, 2, 3]
private def ref7_rows_97 : List ℕ := [76, 112, 0, 0, 0]
private def ref7_ops_97 : List ℕ := [143, 0, 5, 155, 0, 4, 8, 12, 16, 8, 12, 16]
theorem ref7_chk_97 : checkColsMatchRows 7 5 ref7_cols_97 ref7_rows_97 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_97 ref7_ops_97 = true := by decide +kernel
theorem ref7_excl_97 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 97 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_97
  have heq : lv_n7_m5_7.getD 97 [] = ref7_cols_97 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_97) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_98 : List ℕ := [0, 0, 1, 1, 2, 2, 4]
private def ref7_rows_98 : List ℕ := [12, 48, 64, 0, 0]
private def ref7_ops_98 : List ℕ := [11, 0, 5, 155, 0, 4, 8, 12, 16, 8, 12, 16]
theorem ref7_chk_98 : checkColsMatchRows 7 5 ref7_cols_98 ref7_rows_98 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_98 ref7_ops_98 = true := by decide +kernel
theorem ref7_excl_98 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 98 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_98
  have heq : lv_n7_m5_7.getD 98 [] = ref7_cols_98 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_98) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_99 : List ℕ := [0, 0, 1, 1, 2, 2, 5]
private def ref7_rows_99 : List ℕ := [76, 48, 64, 0, 0]
private def ref7_ops_99 : List ℕ := [19, 11, 0, 5, 155, 0, 4, 8, 12, 16, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_99 : checkColsMatchRows 7 5 ref7_cols_99 ref7_rows_99 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_99 ref7_ops_99 = true := by decide +kernel
theorem ref7_excl_99 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 99 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_99
  have heq : lv_n7_m5_7.getD 99 [] = ref7_cols_99 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_99) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_100 : List ℕ := [0, 0, 1, 1, 2, 2, 7]
private def ref7_rows_100 : List ℕ := [76, 112, 64, 0, 0]
private def ref7_ops_100 : List ℕ := [1015, 1, 1019, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_100 : checkColsMatchRows 7 5 ref7_cols_100 ref7_rows_100 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_100 ref7_ops_100 = true := by decide +kernel
theorem ref7_excl_100 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 100 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_100
  have heq : lv_n7_m5_7.getD 100 [] = ref7_cols_100 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_100) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_101 : List ℕ := [0, 0, 1, 1, 2, 3, 4]
private def ref7_rows_101 : List ℕ := [44, 48, 64, 0, 0]
private def ref7_ops_101 : List ℕ := [23, 1, 19, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_101 : checkColsMatchRows 7 5 ref7_cols_101 ref7_rows_101 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_101 ref7_ops_101 = true := by decide +kernel
theorem ref7_excl_101 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 101 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_101
  have heq : lv_n7_m5_7.getD 101 [] = ref7_cols_101 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_101) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_102 : List ℕ := [0, 0, 1, 1, 2, 3, 6]
private def ref7_rows_102 : List ℕ := [44, 112, 64, 0, 0]
private def ref7_ops_102 : List ℕ := [539, 1, 19, 0, 5, 11, 0, 4, 8, 12, 16, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_102 : checkColsMatchRows 7 5 ref7_cols_102 ref7_rows_102 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_102 ref7_ops_102 = true := by decide +kernel
theorem ref7_excl_102 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 102 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_102
  have heq : lv_n7_m5_7.getD 102 [] = ref7_cols_102 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_102) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_103 : List ℕ := [0, 0, 1, 1, 2, 4, 6]
private def ref7_rows_103 : List ℕ := [12, 80, 96, 0, 0]
private def ref7_ops_103 : List ℕ := [27, 1, 2051, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_103 : checkColsMatchRows 7 5 ref7_cols_103 ref7_rows_103 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_103 ref7_ops_103 = true := by decide +kernel
theorem ref7_excl_103 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 103 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_103
  have heq : lv_n7_m5_7.getD 103 [] = ref7_cols_103 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_103) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_104 : List ℕ := [0, 0, 1, 1, 2, 4, 7]
private def ref7_rows_104 : List ℕ := [76, 80, 96, 0, 0]
private def ref7_ops_104 : List ℕ := [1775, 0, 4, 8, 12, 16]
theorem ref7_chk_104 : checkColsMatchRows 7 5 ref7_cols_104 ref7_rows_104 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_104 ref7_ops_104 = true := by decide +kernel
theorem ref7_excl_104 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 104 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_104
  have heq : lv_n7_m5_7.getD 104 [] = ref7_cols_104 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_104) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_105 : List ℕ := [0, 0, 1, 1, 2, 4, 8]
private def ref7_rows_105 : List ℕ := [12, 16, 32, 64, 0]
private def ref7_ops_105 : List ℕ := [11, 0, 4, 8, 12, 16]
theorem ref7_chk_105 : checkColsMatchRows 7 5 ref7_cols_105 ref7_rows_105 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_105 ref7_ops_105 = true := by decide +kernel
theorem ref7_excl_105 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 105 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_105
  have heq : lv_n7_m5_7.getD 105 [] = ref7_cols_105 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_105) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_106 : List ℕ := [0, 0, 1, 1, 2, 4, 9]
private def ref7_rows_106 : List ℕ := [76, 16, 32, 64, 0]
private def ref7_ops_106 : List ℕ := [11, 1, 3, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_106 : checkColsMatchRows 7 5 ref7_cols_106 ref7_rows_106 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_106 ref7_ops_106 = true := by decide +kernel
theorem ref7_excl_106 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 106 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_106
  have heq : lv_n7_m5_7.getD 106 [] = ref7_cols_106 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_106) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_107 : List ℕ := [0, 0, 1, 1, 2, 4, 10]
private def ref7_rows_107 : List ℕ := [12, 80, 32, 64, 0]
private def ref7_ops_107 : List ℕ := [11, 0, 5, 19, 1, 151, 0, 4, 8, 13, 539, 0, 4, 9, 1167, 0, 4, 8, 12, 17, 1411, 0, 4, 9, 1447, 1, 1523, 0, 4, 8, 12, 16, 4, 8, 12, 16, 12, 16, 12, 16, 16, 4, 8, 12, 16, 8, 12, 16]
theorem ref7_chk_107 : checkColsMatchRows 7 5 ref7_cols_107 ref7_rows_107 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_107 ref7_ops_107 = true := by decide +kernel
theorem ref7_excl_107 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 107 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_107
  have heq : lv_n7_m5_7.getD 107 [] = ref7_cols_107 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_107) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_108 : List ℕ := [0, 0, 1, 1, 2, 5, 6]
private def ref7_rows_108 : List ℕ := [44, 80, 96, 0, 0]
private def ref7_ops_108 : List ℕ := [1523, 1, 1015, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_108 : checkColsMatchRows 7 5 ref7_cols_108 ref7_rows_108 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_108 ref7_ops_108 = true := by decide +kernel
theorem ref7_excl_108 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 108 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_108
  have heq : lv_n7_m5_7.getD 108 [] = ref7_cols_108 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_108) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_109 : List ℕ := [0, 0, 1, 1, 2, 5, 10]
private def ref7_rows_109 : List ℕ := [44, 80, 32, 64, 0]
private def ref7_ops_109 : List ℕ := [19, 11, 0, 5, 151, 0, 4, 8, 13, 539, 0, 4, 9, 1155, 0, 4, 8, 12, 17, 1199, 0, 4, 9, 1447, 0, 4, 8, 12, 16, 12, 16, 12, 16, 16, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_109 : checkColsMatchRows 7 5 ref7_cols_109 ref7_rows_109 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_109 ref7_ops_109 = true := by decide +kernel
theorem ref7_excl_109 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 109 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_109
  have heq : lv_n7_m5_7.getD 109 [] = ref7_cols_109 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_109) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_110 : List ℕ := [0, 0, 1, 1, 2, 5, 11]
private def ref7_rows_110 : List ℕ := [108, 80, 32, 64, 0]
private def ref7_ops_110 : List ℕ := [19, 1, 27, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_110 : checkColsMatchRows 7 5 ref7_cols_110 ref7_rows_110 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_110 ref7_ops_110 = true := by decide +kernel
theorem ref7_excl_110 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 110 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_110
  have heq : lv_n7_m5_7.getD 110 [] = ref7_cols_110 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_110) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_111 : List ℕ := [0, 0, 1, 1, 2, 6, 6]
private def ref7_rows_111 : List ℕ := [12, 112, 96, 0, 0]
private def ref7_ops_111 : List ℕ := [1015, 1775, 0, 5, 1787, 0, 4, 9, 3691, 0, 4, 8, 12, 16, 12, 16, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_111 : checkColsMatchRows 7 5 ref7_cols_111 ref7_rows_111 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_111 ref7_ops_111 = true := by decide +kernel
theorem ref7_excl_111 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 111 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_111
  have heq : lv_n7_m5_7.getD 111 [] = ref7_cols_111 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_111) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_112 : List ℕ := [0, 0, 1, 1, 2, 6, 7]
private def ref7_rows_112 : List ℕ := [76, 112, 96, 0, 0]
private def ref7_ops_112 : List ℕ := [1015, 1, 1019, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_112 : checkColsMatchRows 7 5 ref7_cols_112 ref7_rows_112 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_112 ref7_ops_112 = true := by decide +kernel
theorem ref7_excl_112 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 112 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_112
  have heq : lv_n7_m5_7.getD 112 [] = ref7_cols_112 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_112) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_113 : List ℕ := [0, 0, 1, 1, 2, 6, 10]
private def ref7_rows_113 : List ℕ := [12, 112, 32, 64, 0]
private def ref7_ops_113 : List ℕ := [11, 0, 19, 1, 535, 0, 4, 8, 13, 539, 0, 4, 9, 1539, 0, 4, 8, 12, 17, 2567, 0, 4, 8, 12, 17, 23, 1, 1051, 0, 4, 8, 12, 16, 4, 8, 12, 16, 12, 16, 16, 4, 8, 12, 16, 8, 12, 16]
theorem ref7_chk_113 : checkColsMatchRows 7 5 ref7_cols_113 ref7_rows_113 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_113 ref7_ops_113 = true := by decide +kernel
theorem ref7_excl_113 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 113 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_113
  have heq : lv_n7_m5_7.getD 113 [] = ref7_cols_113 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_113) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

public theorem ref7_range_2 (idx : ℕ) (hlo : 76 ≤ idx) (hhi : idx < 114) : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD idx []) := by
  have hcases : idx = 76 ∨ idx = 77 ∨ idx = 78 ∨ idx = 79 ∨ idx = 80 ∨ idx = 81 ∨ idx = 82 ∨ idx = 83 ∨ idx = 84 ∨ idx = 85 ∨ idx = 86 ∨ idx = 87 ∨ idx = 88 ∨ idx = 89 ∨ idx = 90 ∨ idx = 91 ∨ idx = 92 ∨ idx = 93 ∨ idx = 94 ∨ idx = 95 ∨ idx = 96 ∨ idx = 97 ∨ idx = 98 ∨ idx = 99 ∨ idx = 100 ∨ idx = 101 ∨ idx = 102 ∨ idx = 103 ∨ idx = 104 ∨ idx = 105 ∨ idx = 106 ∨ idx = 107 ∨ idx = 108 ∨ idx = 109 ∨ idx = 110 ∨ idx = 111 ∨ idx = 112 ∨ idx = 113 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ref7_excl_76
  · exact ref7_excl_77
  · exact ref7_excl_78
  · exact ref7_excl_79
  · exact ref7_excl_80
  · exact ref7_excl_81
  · exact ref7_excl_82
  · exact ref7_excl_83
  · exact ref7_excl_84
  · exact ref7_excl_85
  · exact ref7_excl_86
  · exact ref7_excl_87
  · exact ref7_excl_88
  · exact ref7_excl_89
  · exact ref7_excl_90
  · exact ref7_excl_91
  · exact ref7_excl_92
  · exact ref7_excl_93
  · exact ref7_excl_94
  · exact ref7_excl_95
  · exact ref7_excl_96
  · exact ref7_excl_97
  · exact ref7_excl_98
  · exact ref7_excl_99
  · exact ref7_excl_100
  · exact ref7_excl_101
  · exact ref7_excl_102
  · exact ref7_excl_103
  · exact ref7_excl_104
  · exact ref7_excl_105
  · exact ref7_excl_106
  · exact ref7_excl_107
  · exact ref7_excl_108
  · exact ref7_excl_109
  · exact ref7_excl_110
  · exact ref7_excl_111
  · exact ref7_excl_112
  · exact ref7_excl_113

end Hypercube110a
