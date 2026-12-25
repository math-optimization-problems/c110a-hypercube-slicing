module
/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file ../LICENSE.
-/

public import Hypercube110a.Cert7Levels

namespace Hypercube110a

private def ref7_cols_114 : List ℕ := [0, 0, 1, 1, 2, 6, 11]
private def ref7_rows_114 : List ℕ := [76, 112, 32, 64, 0]
private def ref7_ops_114 : List ℕ := [1015, 1, 1019, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_114 : checkColsMatchRows 7 5 ref7_cols_114 ref7_rows_114 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_114 ref7_ops_114 = true := by decide +kernel
theorem ref7_excl_114 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 114 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_114
  have heq : lv_n7_m5_7.getD 114 [] = ref7_cols_114 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_114) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_115 : List ℕ := [0, 0, 1, 1, 2, 7, 7]
private def ref7_rows_115 : List ℕ := [108, 112, 96, 0, 0]
private def ref7_ops_115 : List ℕ := [1015, 1, 1523, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_115 : checkColsMatchRows 7 5 ref7_cols_115 ref7_rows_115 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_115 ref7_ops_115 = true := by decide +kernel
theorem ref7_excl_115 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 115 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_115
  have heq : lv_n7_m5_7.getD 115 [] = ref7_cols_115 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_115) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_116 : List ℕ := [0, 0, 1, 1, 2, 7, 11]
private def ref7_rows_116 : List ℕ := [108, 112, 32, 64, 0]
private def ref7_ops_116 : List ℕ := [751, 0, 4, 8, 12, 17, 1015, 1, 1051, 1, 19, 0, 5, 3, 0, 4, 8, 12, 16, 8, 12, 16, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_116 : checkColsMatchRows 7 5 ref7_cols_116 ref7_rows_116 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_116 ref7_ops_116 = true := by decide +kernel
theorem ref7_excl_116 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 116 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_116
  have heq : lv_n7_m5_7.getD 116 [] = ref7_cols_116 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_116) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_117 : List ℕ := [0, 0, 1, 1, 6, 6, 7]
private def ref7_rows_117 : List ℕ := [76, 112, 112, 0, 0]
private def ref7_ops_117 : List ℕ := [535, 1, 539, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_117 : checkColsMatchRows 7 5 ref7_cols_117 ref7_rows_117 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_117 ref7_ops_117 = true := by decide +kernel
theorem ref7_excl_117 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 117 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_117
  have heq : lv_n7_m5_7.getD 117 [] = ref7_cols_117 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_117) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_118 : List ℕ := [0, 0, 1, 1, 6, 6, 10]
private def ref7_rows_118 : List ℕ := [12, 112, 48, 64, 0]
private def ref7_ops_118 : List ℕ := [539, 19, 0, 5, 11, 0, 4, 9, 131, 0, 4, 8, 13, 175, 0, 4, 8, 12, 17, 423, 0, 4, 8, 12, 16, 16, 12, 16, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_118 : checkColsMatchRows 7 5 ref7_cols_118 ref7_rows_118 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_118 ref7_ops_118 = true := by decide +kernel
theorem ref7_excl_118 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 118 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_118
  have heq : lv_n7_m5_7.getD 118 [] = ref7_cols_118 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_118) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_119 : List ℕ := [0, 0, 1, 1, 6, 7, 10]
private def ref7_rows_119 : List ℕ := [44, 112, 48, 64, 0]
private def ref7_ops_119 : List ℕ := [539, 1, 19, 0, 5, 11, 0, 4, 9, 143, 0, 4, 8, 13, 387, 0, 4, 8, 12, 17, 423, 1, 499, 0, 4, 8, 12, 16, 4, 8, 12, 16, 16, 12, 16, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_119 : checkColsMatchRows 7 5 ref7_cols_119 ref7_rows_119 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_119 ref7_ops_119 = true := by decide +kernel
theorem ref7_excl_119 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 119 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_119
  have heq : lv_n7_m5_7.getD 119 [] = ref7_cols_119 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_119) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_120 : List ℕ := [0, 0, 1, 1, 6, 10, 12]
private def ref7_rows_120 : List ℕ := [12, 48, 80, 96, 0]
private def ref7_ops_120 : List ℕ := [423, 0, 4, 8, 12, 499, 1, 1015, 0, 5, 1775, 0, 4, 8, 12, 16, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_120 : checkColsMatchRows 7 5 ref7_cols_120 ref7_rows_120 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_120 ref7_ops_120 = true := by decide +kernel
theorem ref7_excl_120 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 120 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_120
  have heq : lv_n7_m5_7.getD 120 [] = ref7_cols_120 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_120) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_121 : List ℕ := [0, 0, 1, 2, 3, 3, 4]
private def ref7_rows_121 : List ℕ := [52, 56, 64, 0, 0]
private def ref7_ops_121 : List ℕ := [535, 0, 4, 9, 2547, 0, 4, 9, 19, 1, 15, 0, 5, 3, 0, 4, 8, 12, 16, 8, 12, 16, 5, 11, 1, 3, 0, 4, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16, 12, 16, 12, 16]
theorem ref7_chk_121 : checkColsMatchRows 7 5 ref7_cols_121 ref7_rows_121 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_121 ref7_ops_121 = true := by decide +kernel
theorem ref7_excl_121 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 121 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_121
  have heq : lv_n7_m5_7.getD 121 [] = ref7_cols_121 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_121) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_122 : List ℕ := [0, 0, 1, 2, 3, 3, 5]
private def ref7_rows_122 : List ℕ := [116, 56, 64, 0, 0]
private def ref7_ops_122 : List ℕ := [15, 1, 19, 0, 5, 11, 0, 4, 8, 12, 16, 8, 12, 16, 5, 3, 1, 11, 0, 4, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16]
theorem ref7_chk_122 : checkColsMatchRows 7 5 ref7_cols_122 ref7_rows_122 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_122 ref7_ops_122 = true := by decide +kernel
theorem ref7_excl_122 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 122 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_122
  have heq : lv_n7_m5_7.getD 122 [] = ref7_cols_122 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_122) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_123 : List ℕ := [0, 0, 1, 2, 3, 4, 5]
private def ref7_rows_123 : List ℕ := [84, 24, 96, 0, 0]
private def ref7_ops_123 : List ℕ := [539, 0, 4, 9, 523, 0, 4, 8, 12, 16, 12, 16]
theorem ref7_chk_123 : checkColsMatchRows 7 5 ref7_cols_123 ref7_rows_123 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_123 ref7_ops_123 = true := by decide +kernel
theorem ref7_excl_123 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 123 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_123
  have heq : lv_n7_m5_7.getD 123 [] = ref7_cols_123 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_123) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_124 : List ℕ := [0, 0, 1, 2, 3, 4, 7]
private def ref7_rows_124 : List ℕ := [84, 88, 96, 0, 0]
private def ref7_ops_124 : List ℕ := [1523, 0, 4, 8, 12, 16]
theorem ref7_chk_124 : checkColsMatchRows 7 5 ref7_cols_124 ref7_rows_124 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_124 ref7_ops_124 = true := by decide +kernel
theorem ref7_excl_124 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 124 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_124
  have heq : lv_n7_m5_7.getD 124 [] = ref7_cols_124 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_124) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_125 : List ℕ := [0, 0, 1, 2, 3, 4, 8]
private def ref7_rows_125 : List ℕ := [20, 24, 32, 64, 0]
private def ref7_ops_125 : List ℕ := [19, 0, 4, 8, 12, 16]
theorem ref7_chk_125 : checkColsMatchRows 7 5 ref7_cols_125 ref7_rows_125 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_125 ref7_ops_125 = true := by decide +kernel
theorem ref7_excl_125 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 125 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_125
  have heq : lv_n7_m5_7.getD 125 [] = ref7_cols_125 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_125) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_126 : List ℕ := [0, 0, 1, 2, 3, 4, 9]
private def ref7_rows_126 : List ℕ := [84, 24, 32, 64, 0]
private def ref7_ops_126 : List ℕ := [19, 1, 15, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_126 : checkColsMatchRows 7 5 ref7_cols_126 ref7_rows_126 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_126 ref7_ops_126 = true := by decide +kernel
theorem ref7_excl_126 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 126 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_126
  have heq : lv_n7_m5_7.getD 126 [] = ref7_cols_126 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_126) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_127 : List ℕ := [0, 0, 1, 2, 3, 4, 11]
private def ref7_rows_127 : List ℕ := [84, 88, 32, 64, 0]
private def ref7_ops_127 : List ℕ := [539, 0, 4, 9, 1523, 0, 4, 9, 1263, 0, 4, 8, 12, 17, 1131, 0, 4, 8, 13, 1063, 0, 4, 8, 12, 16, 16, 12, 16, 12, 16]
theorem ref7_chk_127 : checkColsMatchRows 7 5 ref7_cols_127 ref7_rows_127 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_127 ref7_ops_127 = true := by decide +kernel
theorem ref7_excl_127 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 127 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_127
  have heq : lv_n7_m5_7.getD 127 [] = ref7_cols_127 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_127) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_128 : List ℕ := [0, 0, 1, 2, 3, 5, 5]
private def ref7_rows_128 : List ℕ := [116, 24, 96, 0, 0]
private def ref7_ops_128 : List ℕ := [259, 0, 4, 15, 1, 19, 0, 4, 9, 523, 0, 4, 8, 12, 16, 12, 16, 4, 8, 12, 16, 12, 16]
theorem ref7_chk_128 : checkColsMatchRows 7 5 ref7_cols_128 ref7_rows_128 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_128 ref7_ops_128 = true := by decide +kernel
theorem ref7_excl_128 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 128 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_128
  have heq : lv_n7_m5_7.getD 128 [] = ref7_cols_128 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_128) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_129 : List ℕ := [0, 0, 1, 2, 3, 5, 6]
private def ref7_rows_129 : List ℕ := [52, 88, 96, 0, 0]
private def ref7_ops_129 : List ℕ := [1035, 0, 5, 1043, 0, 4, 8, 12, 16, 8, 12, 16]
theorem ref7_chk_129 : checkColsMatchRows 7 5 ref7_cols_129 ref7_rows_129 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_129 ref7_ops_129 = true := by decide +kernel
theorem ref7_excl_129 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 129 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_129
  have heq : lv_n7_m5_7.getD 129 [] = ref7_cols_129 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_129) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_130 : List ℕ := [0, 0, 1, 2, 3, 5, 7]
private def ref7_rows_130 : List ℕ := [116, 88, 96, 0, 0]
private def ref7_ops_130 : List ℕ := [1523, 1, 1775, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_130 : checkColsMatchRows 7 5 ref7_cols_130 ref7_rows_130 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_130 ref7_ops_130 = true := by decide +kernel
theorem ref7_excl_130 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 130 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_130
  have heq : lv_n7_m5_7.getD 130 [] = ref7_cols_130 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_130) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_131 : List ℕ := [0, 0, 1, 2, 3, 5, 9]
private def ref7_rows_131 : List ℕ := [116, 24, 32, 64, 0]
private def ref7_ops_131 : List ℕ := [15, 1, 19, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_131 : checkColsMatchRows 7 5 ref7_cols_131 ref7_rows_131 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_131 ref7_ops_131 = true := by decide +kernel
theorem ref7_excl_131 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 131 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_131
  have heq : lv_n7_m5_7.getD 131 [] = ref7_cols_131 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_131) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_132 : List ℕ := [0, 0, 1, 2, 3, 5, 10]
private def ref7_rows_132 : List ℕ := [52, 88, 32, 64, 0]
private def ref7_ops_132 : List ℕ := [19, 1, 15, 0, 5, 3, 0, 4, 8, 12, 16, 8, 12, 16, 5, 11, 1, 3, 0, 4, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16]
theorem ref7_chk_132 : checkColsMatchRows 7 5 ref7_cols_132 ref7_rows_132 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_132 ref7_ops_132 = true := by decide +kernel
theorem ref7_excl_132 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 132 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_132
  have heq : lv_n7_m5_7.getD 132 [] = ref7_cols_132 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_132) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_133 : List ℕ := [0, 0, 1, 2, 3, 5, 11]
private def ref7_rows_133 : List ℕ := [116, 88, 32, 64, 0]
private def ref7_ops_133 : List ℕ := [15, 1, 19, 0, 5, 11, 0, 4, 8, 12, 16, 8, 12, 16, 5, 3, 1, 11, 0, 4, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16]
theorem ref7_chk_133 : checkColsMatchRows 7 5 ref7_cols_133 ref7_rows_133 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_133 ref7_ops_133 = true := by decide +kernel
theorem ref7_excl_133 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 133 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_133
  have heq : lv_n7_m5_7.getD 133 [] = ref7_cols_133 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_133) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_134 : List ℕ := [0, 0, 1, 2, 3, 7, 7]
private def ref7_rows_134 : List ℕ := [116, 120, 96, 0, 0]
private def ref7_ops_134 : List ℕ := [39, 0, 4, 3971, 0, 4, 67, 0, 4, 3975, 0, 4, 3, 1, 1043, 0, 5, 23, 0, 4, 8, 12, 16, 8, 12, 16, 5, 1043, 1, 23, 0, 4, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16, 12, 16, 12, 16, 12, 16, 12, 16]
theorem ref7_chk_134 : checkColsMatchRows 7 5 ref7_cols_134 ref7_rows_134 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_134 ref7_ops_134 = true := by decide +kernel
theorem ref7_excl_134 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 134 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_134
  have heq : lv_n7_m5_7.getD 134 [] = ref7_cols_134 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_134) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_135 : List ℕ := [0, 0, 1, 2, 3, 7, 11]
private def ref7_rows_135 : List ℕ := [116, 120, 32, 64, 0]
private def ref7_ops_135 : List ℕ := [499, 0, 4, 8, 12, 17, 3091, 0, 4, 8, 12, 17, 3, 1, 11, 0, 5, 19, 0, 4, 8, 12, 16, 8, 12, 16, 5, 15, 1, 19, 0, 4, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16]
theorem ref7_chk_135 : checkColsMatchRows 7 5 ref7_cols_135 ref7_rows_135 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_135 ref7_ops_135 = true := by decide +kernel
theorem ref7_excl_135 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 135 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_135
  have heq : lv_n7_m5_7.getD 135 [] = ref7_cols_135 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_135) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_136 : List ℕ := [0, 0, 1, 2, 4, 7, 7]
private def ref7_rows_136 : List ℕ := [100, 104, 112, 0, 0]
private def ref7_ops_136 : List ℕ := [1015, 0, 4, 8, 12, 16]
theorem ref7_chk_136 : checkColsMatchRows 7 5 ref7_cols_136 ref7_rows_136 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_136 ref7_ops_136 = true := by decide +kernel
theorem ref7_excl_136 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 136 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_136
  have heq : lv_n7_m5_7.getD 136 [] = ref7_cols_136 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_136) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_137 : List ℕ := [0, 0, 1, 2, 4, 7, 8]
private def ref7_rows_137 : List ℕ := [36, 40, 48, 64, 0]
private def ref7_ops_137 : List ℕ := [23, 0, 4, 8, 12, 16]
theorem ref7_chk_137 : checkColsMatchRows 7 5 ref7_cols_137 ref7_rows_137 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_137 ref7_ops_137 = true := by decide +kernel
theorem ref7_excl_137 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 137 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_137
  have heq : lv_n7_m5_7.getD 137 [] = ref7_cols_137 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_137) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_138 : List ℕ := [0, 0, 1, 2, 4, 7, 9]
private def ref7_rows_138 : List ℕ := [100, 40, 48, 64, 0]
private def ref7_ops_138 : List ℕ := [1019, 0, 4, 8, 12, 16]
theorem ref7_chk_138 : checkColsMatchRows 7 5 ref7_cols_138 ref7_rows_138 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_138 ref7_ops_138 = true := by decide +kernel
theorem ref7_excl_138 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 138 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_138
  have heq : lv_n7_m5_7.getD 138 [] = ref7_cols_138 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_138) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_139 : List ℕ := [0, 0, 1, 2, 4, 8, 15]
private def ref7_rows_139 : List ℕ := [68, 72, 80, 96, 0]
private def ref7_ops_139 : List ℕ := [27, 0, 4, 8, 12, 16]
theorem ref7_chk_139 : checkColsMatchRows 7 5 ref7_cols_139 ref7_rows_139 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_139 ref7_ops_139 = true := by decide +kernel
theorem ref7_excl_139 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 139 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_139
  have heq : lv_n7_m5_7.getD 139 [] = ref7_cols_139 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_139) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_140 : List ℕ := [0, 0, 1, 2, 4, 9, 9]
private def ref7_rows_140 : List ℕ := [100, 8, 16, 96, 0]
private def ref7_ops_140 : List ℕ := [23, 1, 3, 0, 4, 8, 13, 47, 0, 4, 9, 51, 0, 5, 295, 0, 4, 8, 12, 17, 363, 0, 5, 499, 0, 4, 9, 503, 1, 751, 0, 4, 8, 12, 17, 551, 0, 4, 8, 12, 16, 4, 8, 12, 16, 12, 16, 8, 12, 16, 8, 12, 16, 12, 16, 16, 4, 8, 12, 16]
theorem ref7_chk_140 : checkColsMatchRows 7 5 ref7_cols_140 ref7_rows_140 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_140 ref7_ops_140 = true := by decide +kernel
theorem ref7_excl_140 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 140 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_140
  have heq : lv_n7_m5_7.getD 140 [] = ref7_cols_140 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_140) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_141 : List ℕ := [0, 0, 1, 2, 4, 9, 10]
private def ref7_rows_141 : List ℕ := [36, 72, 16, 96, 0]
private def ref7_ops_141 : List ℕ := [23, 0, 5, 1043, 0, 4, 8, 12, 16, 8, 12, 16]
theorem ref7_chk_141 : checkColsMatchRows 7 5 ref7_cols_141 ref7_rows_141 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_141 ref7_ops_141 = true := by decide +kernel
theorem ref7_excl_141 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 141 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_141
  have heq : lv_n7_m5_7.getD 141 [] = ref7_cols_141 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_141) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_142 : List ℕ := [0, 0, 1, 2, 4, 9, 11]
private def ref7_rows_142 : List ℕ := [100, 72, 16, 96, 0]
private def ref7_ops_142 : List ℕ := [27, 1, 15, 0, 4, 8, 13, 275, 0, 4, 8, 12, 16, 16, 4, 8, 12, 16]
theorem ref7_chk_142 : checkColsMatchRows 7 5 ref7_cols_142 ref7_rows_142 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_142 ref7_ops_142 = true := by decide +kernel
theorem ref7_excl_142 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 142 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_142
  have heq : lv_n7_m5_7.getD 142 [] = ref7_cols_142 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_142) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_143 : List ℕ := [0, 0, 1, 2, 4, 9, 14]
private def ref7_rows_143 : List ℕ := [36, 72, 80, 96, 0]
private def ref7_ops_143 : List ℕ := [27, 1, 2051, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_143 : checkColsMatchRows 7 5 ref7_cols_143 ref7_rows_143 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_143 ref7_ops_143 = true := by decide +kernel
theorem ref7_excl_143 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 143 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_143
  have heq : lv_n7_m5_7.getD 143 [] = ref7_cols_143 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_143) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_144 : List ℕ := [0, 0, 1, 2, 5, 5, 6]
private def ref7_rows_144 : List ℕ := [52, 72, 112, 0, 0]
private def ref7_ops_144 : List ℕ := [535, 0, 539, 1, 2067, 0, 4, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16]
theorem ref7_chk_144 : checkColsMatchRows 7 5 ref7_cols_144 ref7_rows_144 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_144 ref7_ops_144 = true := by decide +kernel
theorem ref7_excl_144 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 144 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_144
  have heq : lv_n7_m5_7.getD 144 [] = ref7_cols_144 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_144) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_145 : List ℕ := [0, 0, 1, 2, 5, 5, 7]
private def ref7_rows_145 : List ℕ := [116, 72, 112, 0, 0]
private def ref7_ops_145 : List ℕ := [259, 0, 4, 9, 15, 1, 27, 0, 4, 8, 12, 16, 4, 8, 12, 16, 12, 16]
theorem ref7_chk_145 : checkColsMatchRows 7 5 ref7_cols_145 ref7_rows_145 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_145 ref7_ops_145 = true := by decide +kernel
theorem ref7_excl_145 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 145 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_145
  have heq : lv_n7_m5_7.getD 145 [] = ref7_cols_145 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_145) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_146 : List ℕ := [0, 0, 1, 2, 5, 5, 9]
private def ref7_rows_146 : List ℕ := [116, 8, 48, 64, 0]
private def ref7_ops_146 : List ℕ := [19, 3, 0, 4, 9, 47, 0, 4, 8, 13, 295, 0, 4, 8, 12, 17, 363, 0, 5, 499, 0, 4, 8, 12, 16, 8, 12, 16, 16, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_146 : checkColsMatchRows 7 5 ref7_cols_146 ref7_rows_146 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_146 ref7_ops_146 = true := by decide +kernel
theorem ref7_excl_146 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 146 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_146
  have heq : lv_n7_m5_7.getD 146 [] = ref7_cols_146 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_146) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_147 : List ℕ := [0, 0, 1, 2, 5, 5, 10]
private def ref7_rows_147 : List ℕ := [52, 72, 48, 64, 0]
private def ref7_ops_147 : List ℕ := [19, 1, 15, 0, 4, 9, 283, 0, 4, 8, 12, 16, 12, 16, 5, 523, 0, 4, 8, 13, 663, 0, 4, 8, 12, 17, 1667, 0, 4, 8, 12, 16, 16, 8, 12, 16]
theorem ref7_chk_147 : checkColsMatchRows 7 5 ref7_cols_147 ref7_rows_147 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_147 ref7_ops_147 = true := by decide +kernel
theorem ref7_excl_147 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 147 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_147
  have heq : lv_n7_m5_7.getD 147 [] = ref7_cols_147 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_147) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_148 : List ℕ := [0, 0, 1, 2, 5, 5, 11]
private def ref7_rows_148 : List ℕ := [116, 72, 48, 64, 0]
private def ref7_ops_148 : List ℕ := [15, 1, 19, 0, 5, 27, 0, 4, 9, 2059, 0, 4, 8, 12, 16, 12, 16, 8, 12, 16, 4, 9, 259, 0, 4, 8, 13, 283, 1, 2315, 0, 4, 8, 12, 17, 263, 0, 4, 8, 13, 2067, 0, 4, 9, 2059, 0, 4, 8, 12, 16, 12, 16, 16, 4, 8, 12, 16, 16, 12, 16]
theorem ref7_chk_148 : checkColsMatchRows 7 5 ref7_cols_148 ref7_rows_148 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_148 ref7_ops_148 = true := by decide +kernel
theorem ref7_excl_148 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 148 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_148
  have heq : lv_n7_m5_7.getD 148 [] = ref7_cols_148 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_148) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_149 : List ℕ := [0, 0, 1, 2, 5, 6, 7]
private def ref7_rows_149 : List ℕ := [84, 104, 112, 0, 0]
private def ref7_ops_149 : List ℕ := [1015, 1, 1019, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_149 : checkColsMatchRows 7 5 ref7_cols_149 ref7_rows_149 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_149 ref7_ops_149 = true := by decide +kernel
theorem ref7_excl_149 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 149 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_149
  have heq : lv_n7_m5_7.getD 149 [] = ref7_cols_149 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_149) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_150 : List ℕ := [0, 0, 1, 2, 5, 6, 9]
private def ref7_rows_150 : List ℕ := [84, 40, 48, 64, 0]
private def ref7_ops_150 : List ℕ := [23, 19, 0, 5, 539, 0, 4, 8, 12, 16, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_150 : checkColsMatchRows 7 5 ref7_cols_150 ref7_rows_150 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_150 ref7_ops_150 = true := by decide +kernel
theorem ref7_excl_150 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 150 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_150
  have heq : lv_n7_m5_7.getD 150 [] = ref7_cols_150 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_150) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_151 : List ℕ := [0, 0, 1, 2, 5, 6, 11]
private def ref7_rows_151 : List ℕ := [84, 104, 48, 64, 0]
private def ref7_ops_151 : List ℕ := [539, 0, 523, 0, 4, 8, 13, 2067, 0, 4, 9, 2059, 0, 5, 2063, 1, 2179, 0, 4, 8, 12, 17, 2311, 0, 4, 8, 12, 17, 2583, 0, 4, 8, 12, 17, 1531, 0, 82566, 503, 0, 4, 8, 12, 17, 1523, 0, 4, 9, 1775, 1, 1703, 0, 4, 8, 12, 17, 663, 0, 5, 181574, 26054, 363, 0, 4, 8, 13, 111, 0, 4, 9, 643, 0, 4, 9, 99850, 11626, 155, 0, 4, 11562, 99914, 11626, 73866, 679, 0, 4, 8, 12, 22034, 22098, 15474, 1731, 0, 4, 8, 12, 17, 15474, 45234, 647, 0, 4, 9, 13578, 99914, 74122, 763, 0, 4, 8, 13, 2227, 0, 4, 8, 12, 16, 16, 12, 16, 12, 16, 12, 16, 12, 16, 16, 8, 12, 16, 4, 8, 12, 16, 12, 16, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16, 12, 16, 16, 8, 12, 16]
theorem ref7_chk_151 : checkColsMatchRows 7 5 ref7_cols_151 ref7_rows_151 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_151 ref7_ops_151 = true := by decide +kernel
theorem ref7_excl_151 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 151 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_151
  have heq : lv_n7_m5_7.getD 151 [] = ref7_cols_151 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_151) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

public theorem ref7_range_3 (idx : ℕ) (hlo : 114 ≤ idx) (hhi : idx < 152) : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD idx []) := by
  have hcases : idx = 114 ∨ idx = 115 ∨ idx = 116 ∨ idx = 117 ∨ idx = 118 ∨ idx = 119 ∨ idx = 120 ∨ idx = 121 ∨ idx = 122 ∨ idx = 123 ∨ idx = 124 ∨ idx = 125 ∨ idx = 126 ∨ idx = 127 ∨ idx = 128 ∨ idx = 129 ∨ idx = 130 ∨ idx = 131 ∨ idx = 132 ∨ idx = 133 ∨ idx = 134 ∨ idx = 135 ∨ idx = 136 ∨ idx = 137 ∨ idx = 138 ∨ idx = 139 ∨ idx = 140 ∨ idx = 141 ∨ idx = 142 ∨ idx = 143 ∨ idx = 144 ∨ idx = 145 ∨ idx = 146 ∨ idx = 147 ∨ idx = 148 ∨ idx = 149 ∨ idx = 150 ∨ idx = 151 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ref7_excl_114
  · exact ref7_excl_115
  · exact ref7_excl_116
  · exact ref7_excl_117
  · exact ref7_excl_118
  · exact ref7_excl_119
  · exact ref7_excl_120
  · exact ref7_excl_121
  · exact ref7_excl_122
  · exact ref7_excl_123
  · exact ref7_excl_124
  · exact ref7_excl_125
  · exact ref7_excl_126
  · exact ref7_excl_127
  · exact ref7_excl_128
  · exact ref7_excl_129
  · exact ref7_excl_130
  · exact ref7_excl_131
  · exact ref7_excl_132
  · exact ref7_excl_133
  · exact ref7_excl_134
  · exact ref7_excl_135
  · exact ref7_excl_136
  · exact ref7_excl_137
  · exact ref7_excl_138
  · exact ref7_excl_139
  · exact ref7_excl_140
  · exact ref7_excl_141
  · exact ref7_excl_142
  · exact ref7_excl_143
  · exact ref7_excl_144
  · exact ref7_excl_145
  · exact ref7_excl_146
  · exact ref7_excl_147
  · exact ref7_excl_148
  · exact ref7_excl_149
  · exact ref7_excl_150
  · exact ref7_excl_151

end Hypercube110a
