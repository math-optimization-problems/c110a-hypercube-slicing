module
/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file ../LICENSE.
-/

public import Hypercube110a.Cert7Levels

namespace Hypercube110a

private def ref7_cols_152 : List ℕ := [0, 0, 1, 2, 5, 7, 7]
private def ref7_rows_152 : List ℕ := [116, 104, 112, 0, 0]
private def ref7_ops_152 : List ℕ := [1015, 1, 1051, 1, 1039, 0, 4, 9, 279, 0, 4, 8, 12, 16, 12, 16, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_152 : checkColsMatchRows 7 5 ref7_cols_152 ref7_rows_152 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_152 ref7_ops_152 = true := by decide +kernel
theorem ref7_excl_152 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 152 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_152
  have heq : lv_n7_m5_7.getD 152 [] = ref7_cols_152 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_152) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_153 : List ℕ := [0, 0, 1, 2, 5, 7, 9]
private def ref7_rows_153 : List ℕ := [116, 40, 48, 64, 0]
private def ref7_ops_153 : List ℕ := [1019, 1, 3063, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_153 : checkColsMatchRows 7 5 ref7_cols_153 ref7_rows_153 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_153 ref7_ops_153 = true := by decide +kernel
theorem ref7_excl_153 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 153 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_153
  have heq : lv_n7_m5_7.getD 153 [] = ref7_cols_153 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_153) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_154 : List ℕ := [0, 0, 1, 2, 5, 7, 10]
private def ref7_rows_154 : List ℕ := [52, 104, 48, 64, 0]
private def ref7_ops_154 : List ℕ := [1019, 1, 1015, 0, 4, 9, 1775, 0, 4, 8, 12, 16, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_154 : checkColsMatchRows 7 5 ref7_cols_154 ref7_rows_154 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_154 ref7_ops_154 = true := by decide +kernel
theorem ref7_excl_154 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 154 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_154
  have heq : lv_n7_m5_7.getD 154 [] = ref7_cols_154 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_154) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_155 : List ℕ := [0, 0, 1, 2, 5, 7, 11]
private def ref7_rows_155 : List ℕ := [116, 104, 48, 64, 0]
private def ref7_ops_155 : List ℕ := [499, 0, 4, 8, 12, 17, 239, 0, 4, 8, 13, 107, 0, 4, 9, 39, 0, 5, 3, 1, 23, 0, 4, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16, 12, 16, 16]
theorem ref7_chk_155 : checkColsMatchRows 7 5 ref7_cols_155 ref7_rows_155 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_155 ref7_ops_155 = true := by decide +kernel
theorem ref7_excl_155 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 155 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_155
  have heq : lv_n7_m5_7.getD 155 [] = ref7_cols_155 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_155) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_156 : List ℕ := [0, 0, 1, 2, 5, 9, 12]
private def ref7_rows_156 : List ℕ := [52, 8, 80, 96, 0]
private def ref7_ops_156 : List ℕ := [1775, 1, 2043, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_156 : checkColsMatchRows 7 5 ref7_cols_156 ref7_rows_156 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_156 ref7_ops_156 = true := by decide +kernel
theorem ref7_excl_156 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 156 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_156
  have heq : lv_n7_m5_7.getD 156 [] = ref7_cols_156 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_156) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_157 : List ℕ := [0, 0, 1, 2, 5, 9, 13]
private def ref7_rows_157 : List ℕ := [116, 8, 80, 96, 0]
private def ref7_ops_157 : List ℕ := [27, 2059, 0, 5, 2067, 0, 5, 2583, 0, 4, 8, 12, 17, 3587, 0, 4, 8, 12, 16, 8, 12, 16, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_157 : checkColsMatchRows 7 5 ref7_cols_157 ref7_rows_157 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_157 ref7_ops_157 = true := by decide +kernel
theorem ref7_excl_157 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 157 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_157
  have heq : lv_n7_m5_7.getD 157 [] = ref7_cols_157 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_157) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_158 : List ℕ := [0, 0, 1, 2, 5, 9, 14]
private def ref7_rows_158 : List ℕ := [52, 72, 80, 96, 0]
private def ref7_ops_158 : List ℕ := [1775, 1, 1015, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_158 : checkColsMatchRows 7 5 ref7_cols_158 ref7_rows_158 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_158 ref7_ops_158 = true := by decide +kernel
theorem ref7_excl_158 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 158 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_158
  have heq : lv_n7_m5_7.getD 158 [] = ref7_cols_158 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_158) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_159 : List ℕ := [0, 0, 1, 2, 5, 10, 12]
private def ref7_rows_159 : List ℕ := [20, 40, 80, 96, 0]
private def ref7_ops_159 : List ℕ := [19, 0, 5, 539, 0, 4, 8, 13, 515, 0, 4, 8, 12, 16, 16, 8, 13, 527, 0, 5, 515, 0, 4, 8, 12, 16, 8, 12, 16, 16]
theorem ref7_chk_159 : checkColsMatchRows 7 5 ref7_cols_159 ref7_rows_159 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_159 ref7_ops_159 = true := by decide +kernel
theorem ref7_excl_159 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 159 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_159
  have heq : lv_n7_m5_7.getD 159 [] = ref7_cols_159 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_159) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_160 : List ℕ := [0, 0, 1, 2, 5, 11, 11]
private def ref7_rows_160 : List ℕ := [116, 104, 16, 96, 0]
private def ref7_ops_160 : List ℕ := [499, 0, 4, 9, 875, 0, 4, 8, 12, 17, 623, 0, 4, 8, 12, 16, 12, 17, 239, 0, 4, 9, 107, 0, 4, 8, 13, 39, 0, 5, 3, 1, 23, 0, 4, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16, 16, 12, 16]
theorem ref7_chk_160 : checkColsMatchRows 7 5 ref7_cols_160 ref7_rows_160 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_160 ref7_ops_160 = true := by decide +kernel
theorem ref7_excl_160 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 160 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_160
  have heq : lv_n7_m5_7.getD 160 [] = ref7_cols_160 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_160) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_161 : List ℕ := [0, 0, 1, 2, 5, 11, 12]
private def ref7_rows_161 : List ℕ := [52, 40, 80, 96, 0]
private def ref7_ops_161 : List ℕ := [1043, 0, 4, 9, 1035, 0, 4, 8, 12, 16, 12, 16]
theorem ref7_chk_161 : checkColsMatchRows 7 5 ref7_cols_161 ref7_rows_161 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_161 ref7_ops_161 = true := by decide +kernel
theorem ref7_excl_161 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 161 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_161
  have heq : lv_n7_m5_7.getD 161 [] = ref7_cols_161 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_161) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_162 : List ℕ := [0, 0, 1, 2, 7, 7, 11]
private def ref7_rows_162 : List ℕ := [116, 120, 48, 64, 0]
private def ref7_ops_162 : List ℕ := [499, 0, 4, 8, 12, 17, 239, 0, 4, 8, 13, 107, 0, 4, 9, 39, 0, 4, 8, 12, 16, 12, 16, 16]
theorem ref7_chk_162 : checkColsMatchRows 7 5 ref7_cols_162 ref7_rows_162 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_162 ref7_ops_162 = true := by decide +kernel
theorem ref7_excl_162 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 162 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_162
  have heq : lv_n7_m5_7.getD 162 [] = ref7_cols_162 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_162) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_163 : List ℕ := [0, 0, 1, 2, 7, 11, 12]
private def ref7_rows_163 : List ℕ := [52, 56, 80, 96, 0]
private def ref7_ops_163 : List ℕ := [507, 0, 4, 8, 12, 17, 239, 1, 363, 0, 5, 535, 0, 4, 8, 13, 523, 0, 5, 527, 1, 1043, 0, 4, 9, 1563, 0, 4, 8, 12, 17, 2547, 0, 4, 9, 2551, 0, 4, 8, 13, 1035, 0, 5, 1039, 1, 2799, 1, 2923, 0, 5, 3311, 1, 3435, 0, 5, 3595, 0, 5, 3599, 1, 167, 0, 4, 9, 643, 0, 4, 8, 12, 17, 679, 0, 4, 165130, 165194, 15978, 141706, 699, 0, 4, 8, 13, 2691, 0, 4, 8, 12, 11314, 165202, 11378, 41170, 759, 0, 5, 1775, 1, 1015, 0, 25606, 26118, 25638, 26150, 15718, 1899, 0, 4, 8, 12, 16, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16, 16, 12, 16, 13, 1155, 0, 4, 8, 12, 17, 1191, 0, 4, 8, 197646, 197710, 15982, 141742, 1211, 0, 4, 9, 3203, 0, 4, 8, 12, 11570, 197714, 11634, 73938, 1267, 0, 5, 1775, 1, 1015, 0, 25606, 26118, 25638, 26150, 15718, 1899, 0, 4, 8, 12, 16, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16, 12, 16, 16, 16, 4, 8, 12, 16, 8, 12, 16, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16, 4, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16, 16, 12, 16, 12, 16, 4, 8, 12, 16, 8, 12, 16, 16, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_163 : checkColsMatchRows 7 5 ref7_cols_163 ref7_rows_163 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_163 ref7_ops_163 = true := by decide +kernel
theorem ref7_excl_163 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 163 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_163
  have heq : lv_n7_m5_7.getD 163 [] = ref7_cols_163 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_163) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_164 : List ℕ := [0, 0, 1, 3, 3, 5, 5]
private def ref7_rows_164 : List ℕ := [124, 24, 96, 0, 0]
private def ref7_ops_164 : List ℕ := [3, 0, 5, 55, 0, 4, 9, 39, 0, 4, 8, 12, 16, 12, 16, 9, 47, 0, 5, 39, 0, 4, 8, 12, 16, 8, 12, 16, 12, 16]
theorem ref7_chk_164 : checkColsMatchRows 7 5 ref7_cols_164 ref7_rows_164 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_164 ref7_ops_164 = true := by decide +kernel
theorem ref7_excl_164 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 164 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_164
  have heq : lv_n7_m5_7.getD 164 [] = ref7_cols_164 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_164) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_165 : List ℕ := [0, 0, 1, 3, 3, 5, 6]
private def ref7_rows_165 : List ℕ := [60, 88, 96, 0, 0]
private def ref7_ops_165 : List ℕ := [1523, 1, 1531, 0, 4, 9, 3311, 0, 4, 8, 12, 16, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_165 : checkColsMatchRows 7 5 ref7_cols_165 ref7_rows_165 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_165 ref7_ops_165 = true := by decide +kernel
theorem ref7_excl_165 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 165 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_165
  have heq : lv_n7_m5_7.getD 165 [] = ref7_cols_165 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_165) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_166 : List ℕ := [0, 0, 1, 3, 3, 5, 9]
private def ref7_rows_166 : List ℕ := [124, 24, 32, 64, 0]
private def ref7_ops_166 : List ℕ := [3, 0, 5, 15, 1, 55, 0, 4, 8, 13, 59, 0, 4, 9, 1063, 0, 4, 8, 12, 17, 1131, 0, 4, 9, 1263, 1, 1531, 0, 4, 8, 12, 16, 4, 8, 12, 16, 12, 16, 12, 16, 16, 4, 8, 12, 16, 8, 12, 16]
theorem ref7_chk_166 : checkColsMatchRows 7 5 ref7_cols_166 ref7_rows_166 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_166 ref7_ops_166 = true := by decide +kernel
theorem ref7_excl_166 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 166 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_166
  have heq : lv_n7_m5_7.getD 166 [] = ref7_cols_166 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_166) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_167 : List ℕ := [0, 0, 1, 3, 3, 5, 10]
private def ref7_rows_167 : List ℕ := [60, 88, 32, 64, 0]
private def ref7_ops_167 : List ℕ := [27, 1, 15, 0, 5, 11, 0, 4, 8, 12, 16, 8, 12, 16, 5, 3, 1, 11, 0, 4, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16]
theorem ref7_chk_167 : checkColsMatchRows 7 5 ref7_cols_167 ref7_rows_167 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_167 ref7_ops_167 = true := by decide +kernel
theorem ref7_excl_167 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 167 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_167
  have heq : lv_n7_m5_7.getD 167 [] = ref7_cols_167 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_167) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_168 : List ℕ := [0, 0, 1, 3, 3, 6, 6]
private def ref7_rows_168 : List ℕ := [28, 120, 96, 0, 0]
private def ref7_ops_168 : List ℕ := [1015, 1, 1523, 0, 5, 1899, 0, 4, 8, 12, 16, 8, 12, 16, 5, 1959, 1, 1899, 0, 4, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16]
theorem ref7_chk_168 : checkColsMatchRows 7 5 ref7_cols_168 ref7_rows_168 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_168 ref7_ops_168 = true := by decide +kernel
theorem ref7_excl_168 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 168 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_168
  have heq : lv_n7_m5_7.getD 168 [] = ref7_cols_168 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_168) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_169 : List ℕ := [0, 0, 1, 3, 3, 6, 10]
private def ref7_rows_169 : List ℕ := [28, 120, 32, 64, 0]
private def ref7_ops_169 : List ℕ := [11, 1, 3, 0, 5, 23, 0, 4, 8, 12, 16, 8, 12, 16, 5, 15, 1, 23, 0, 4, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16]
theorem ref7_chk_169 : checkColsMatchRows 7 5 ref7_cols_169 ref7_rows_169 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_169 ref7_ops_169 = true := by decide +kernel
theorem ref7_excl_169 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 169 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_169
  have heq : lv_n7_m5_7.getD 169 [] = ref7_cols_169 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_169) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_170 : List ℕ := [0, 0, 1, 3, 5, 6, 6]
private def ref7_rows_170 : List ℕ := [28, 104, 112, 0, 0]
private def ref7_ops_170 : List ℕ := [1015, 1, 1051, 1, 1039, 0, 4, 9, 279, 0, 4, 8, 12, 16, 12, 16, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_170 : checkColsMatchRows 7 5 ref7_cols_170 ref7_rows_170 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_170 ref7_ops_170 = true := by decide +kernel
theorem ref7_excl_170 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 170 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_170
  have heq : lv_n7_m5_7.getD 170 [] = ref7_cols_170 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_170) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_171 : List ℕ := [0, 0, 1, 3, 5, 6, 7]
private def ref7_rows_171 : List ℕ := [92, 104, 112, 0, 0]
private def ref7_ops_171 : List ℕ := [1019, 1, 1015, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_171 : checkColsMatchRows 7 5 ref7_cols_171 ref7_rows_171 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_171 ref7_ops_171 = true := by decide +kernel
theorem ref7_excl_171 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 171 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_171
  have heq : lv_n7_m5_7.getD 171 [] = ref7_cols_171 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_171) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_172 : List ℕ := [0, 0, 1, 3, 5, 6, 9]
private def ref7_rows_172 : List ℕ := [92, 40, 48, 64, 0]
private def ref7_ops_172 : List ℕ := [23, 1, 15, 0, 4, 9, 283, 0, 4, 8, 12, 16, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_172 : checkColsMatchRows 7 5 ref7_cols_172 ref7_rows_172 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_172 ref7_ops_172 = true := by decide +kernel
theorem ref7_excl_172 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 172 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_172
  have heq : lv_n7_m5_7.getD 172 [] = ref7_cols_172 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_172) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_173 : List ℕ := [0, 0, 1, 3, 5, 6, 10]
private def ref7_rows_173 : List ℕ := [28, 104, 48, 64, 0]
private def ref7_ops_173 : List ℕ := [1019, 1, 1051, 1, 23, 0, 5, 19, 0, 4, 8, 12, 16, 8, 12, 16, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_173 : checkColsMatchRows 7 5 ref7_cols_173 ref7_rows_173 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_173 ref7_ops_173 = true := by decide +kernel
theorem ref7_excl_173 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 173 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_173
  have heq : lv_n7_m5_7.getD 173 [] = ref7_cols_173 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_173) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_174 : List ℕ := [0, 0, 1, 3, 5, 7, 9]
private def ref7_rows_174 : List ℕ := [124, 40, 48, 64, 0]
private def ref7_ops_174 : List ℕ := [23, 1, 1051, 0, 4, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_174 : checkColsMatchRows 7 5 ref7_cols_174 ref7_rows_174 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_174 ref7_ops_174 = true := by decide +kernel
theorem ref7_excl_174 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 174 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_174
  have heq : lv_n7_m5_7.getD 174 [] = ref7_cols_174 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_174) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_175 : List ℕ := [0, 0, 1, 3, 5, 7, 10]
private def ref7_rows_175 : List ℕ := [60, 104, 48, 64, 0]
private def ref7_ops_175 : List ℕ := [1019, 1015, 0, 4, 9, 1775, 1, 1643, 0, 4, 8, 12, 17, 1959, 0, 5, 1923, 0, 4, 8, 12, 17, 1803, 0, 4, 8, 13, 1299, 0, 4, 8, 12, 16, 16, 8, 12, 16, 4, 8, 12, 16, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_175 : checkColsMatchRows 7 5 ref7_cols_175 ref7_rows_175 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_175 ref7_ops_175 = true := by decide +kernel
theorem ref7_excl_175 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 175 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_175
  have heq : lv_n7_m5_7.getD 175 [] = ref7_cols_175 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_175) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_176 : List ℕ := [0, 0, 1, 3, 5, 9, 14]
private def ref7_rows_176 : List ℕ := [60, 72, 80, 96, 0]
private def ref7_ops_176 : List ℕ := [1959, 0, 4, 8, 12, 16]
theorem ref7_chk_176 : checkColsMatchRows 7 5 ref7_cols_176 ref7_rows_176 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_176 ref7_ops_176 = true := by decide +kernel
theorem ref7_excl_176 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 176 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_176
  have heq : lv_n7_m5_7.getD 176 [] = ref7_cols_176 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_176) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_177 : List ℕ := [0, 0, 1, 3, 5, 10, 10]
private def ref7_rows_177 : List ℕ := [28, 104, 16, 96, 0]
private def ref7_ops_177 : List ℕ := [643, 0, 4, 8, 13, 147, 0, 5, 11, 1, 23, 0, 4, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16, 17, 687, 0, 4, 9, 935, 0, 4, 8, 12, 16, 12, 16]
theorem ref7_chk_177 : checkColsMatchRows 7 5 ref7_cols_177 ref7_rows_177 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_177 ref7_ops_177 = true := by decide +kernel
theorem ref7_excl_177 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 177 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_177
  have heq : lv_n7_m5_7.getD 177 [] = ref7_cols_177 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_177) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_178 : List ℕ := [0, 0, 1, 3, 5, 10, 11]
private def ref7_rows_178 : List ℕ := [92, 104, 16, 96, 0]
private def ref7_ops_178 : List ℕ := [23, 1, 27, 0, 5, 11, 0, 4, 8, 13, 147, 0, 4, 8, 12, 16, 16, 8, 12, 16, 5, 3, 1, 11, 0, 4, 8, 13, 147, 0, 4, 8, 12, 16, 16, 4, 8, 13, 39, 0, 4, 9, 51, 1, 107, 0, 4, 8, 12, 17, 239, 1, 247, 0, 4, 8, 13, 523, 0, 4, 8, 134446, 134478, 196750, 499, 0, 4, 9, 507, 0, 5, 935, 0, 4, 8, 12, 17, 555, 0, 4, 8, 12, 16, 8, 12, 16, 12, 16, 16, 16, 4, 8, 12, 16, 4, 8, 12, 16, 12, 16, 16, 8, 12, 16]
theorem ref7_chk_178 : checkColsMatchRows 7 5 ref7_cols_178 ref7_rows_178 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_178 ref7_ops_178 = true := by decide +kernel
theorem ref7_excl_178 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 178 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_178
  have heq : lv_n7_m5_7.getD 178 [] = ref7_cols_178 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_178) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_179 : List ℕ := [0, 0, 1, 3, 5, 10, 12]
private def ref7_rows_179 : List ℕ := [28, 40, 80, 96, 0]
private def ref7_ops_179 : List ℕ := [1015, 1, 1775, 0, 5, 1523, 0, 4, 8, 12, 16, 8, 12, 16, 5, 1959, 1, 1523, 0, 4, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16]
theorem ref7_chk_179 : checkColsMatchRows 7 5 ref7_cols_179 ref7_rows_179 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_179 ref7_ops_179 = true := by decide +kernel
theorem ref7_excl_179 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 179 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_179
  have heq : lv_n7_m5_7.getD 179 [] = ref7_cols_179 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_179) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_180 : List ℕ := [0, 0, 1, 3, 5, 10, 13]
private def ref7_rows_180 : List ℕ := [92, 40, 80, 96, 0]
private def ref7_ops_180 : List ℕ := [1027, 0, 4, 23, 1, 27, 0, 5, 2059, 0, 4, 8, 12, 16, 8, 12, 16, 4, 8, 12, 16, 12, 16]
theorem ref7_chk_180 : checkColsMatchRows 7 5 ref7_cols_180 ref7_rows_180 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_180 ref7_ops_180 = true := by decide +kernel
theorem ref7_excl_180 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 180 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_180
  have heq : lv_n7_m5_7.getD 180 [] = ref7_cols_180 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_180) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_181 : List ℕ := [0, 0, 1, 3, 6, 6, 7]
private def ref7_rows_181 : List ℕ := [76, 120, 112, 0, 0]
private def ref7_ops_181 : List ℕ := [39, 1, 43, 0, 4, 9, 3, 0, 5, 27, 0, 4, 8, 12, 16, 8, 12, 16, 12, 16, 4, 9, 51, 1, 3, 0, 5, 27, 0, 4, 8, 12, 16, 8, 12, 16, 5, 515, 1, 539, 0, 4, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16, 12, 16]
theorem ref7_chk_181 : checkColsMatchRows 7 5 ref7_cols_181 ref7_rows_181 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_181 ref7_ops_181 = true := by decide +kernel
theorem ref7_excl_181 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 181 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_181
  have heq : lv_n7_m5_7.getD 181 [] = ref7_cols_181 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_181) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_182 : List ℕ := [0, 0, 1, 3, 6, 6, 10]
private def ref7_rows_182 : List ℕ := [12, 120, 48, 64, 0]
private def ref7_ops_182 : List ℕ := [11, 0, 5, 15, 0, 4, 9, 283, 0, 4, 8, 12, 16, 12, 16, 9, 131, 0, 4, 8, 13, 155, 0, 5, 175, 0, 4, 8, 12, 17, 423, 0, 4, 8, 12, 16, 8, 12, 16, 16, 12, 16]
theorem ref7_chk_182 : checkColsMatchRows 7 5 ref7_cols_182 ref7_rows_182 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_182 ref7_ops_182 = true := by decide +kernel
theorem ref7_excl_182 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 182 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_182
  have heq : lv_n7_m5_7.getD 182 [] = ref7_cols_182 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_182) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_183 : List ℕ := [0, 0, 1, 3, 6, 6, 11]
private def ref7_rows_183 : List ℕ := [76, 120, 48, 64, 0]
private def ref7_ops_183 : List ℕ := [155, 0, 5, 2059, 0, 4, 2067, 1, 539, 0, 5, 515, 0, 4, 8, 13, 2191, 0, 4, 8, 12, 17, 2583, 0, 4, 8, 12, 17, 3591, 0, 4, 8, 13, 2071, 1, 1051, 0, 5, 1027, 0, 4, 8, 13, 519, 0, 4, 8, 13, 1031, 0, 4, 8, 13, 3587, 0, 4, 8, 13, 19, 11, 0, 4, 9, 2063, 0, 4, 3631, 1, 41730, 74626, 41890, 25794, 26050, 3883, 0, 4, 3843, 0, 4, 8, 2451, 0, 4, 9, 214090, 74858, 155818, 2839, 0, 4, 8, 12, 165234, 795, 0, 4, 8, 13, 2967, 0, 4, 8, 2703, 0, 4, 8, 12, 165202, 3347, 0, 4, 9, 148490, 164778, 2455, 0, 4, 8, 13, 50766, 98414, 98670, 82574, 3459, 0, 5, 50758, 41062, 83590, 41126, 567, 0, 4, 8, 12, 17, 148114, 140178, 1275, 1, 82434, 82466, 26050, 207, 0, 4, 8, 12, 17, 165202, 165234, 451, 0, 4, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16, 16, 12, 16, 16, 16, 13, 98414, 98670, 49838, 2999, 0, 5, 50758, 73830, 73862, 50854, 1019, 41730, 166210, 74626, 25794, 26050, 1015, 0, 4, 9, 28202, 99018, 1775, 0, 4, 8, 12, 16, 12, 16, 4, 8, 12, 16, 8, 12, 16, 16, 16, 12, 16, 4, 9, 99018, 3879, 1, 41730, 74626, 41890, 25794, 26050, 3883, 0, 4, 8, 12, 16, 4, 8, 12, 16, 12, 16, 12, 16, 12, 16, 4, 8, 12, 16, 16, 16, 16, 16, 8, 12, 16, 4, 8, 12, 16, 16, 16, 8, 12, 16, 4, 8, 12, 16, 12, 16, 11, 1, 19, 0, 3, 0, 4, 9, 39, 0, 4, 8, 13, 535, 0, 4, 8, 13, 7, 0, 4, 9, 23, 0, 539, 1051, 107, 1, 147970, 148002, 26242, 26274, 239, 0, 4, 8, 12, 499, 147970, 148002, 138338, 507, 0, 4, 8, 13, 1551, 0, 4, 8, 12, 17, 1795, 0, 4, 8, 12, 16, 16, 4, 8, 12, 16, 4, 8, 12, 17, 239, 26242, 26274, 243, 0, 4, 9, 759, 0, 4, 8, 12, 16, 12, 16, 4, 8, 12, 16, 4, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16, 12, 16, 16, 16, 12, 16, 8, 12, 16, 5, 19, 15, 0, 4, 9, 283, 0, 4, 8, 12, 16, 12, 16, 4, 8, 12, 16, 8, 12, 16, 12, 16]
theorem ref7_chk_183 : checkColsMatchRows 7 5 ref7_cols_183 ref7_rows_183 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_183 ref7_ops_183 = true := by decide +kernel
theorem ref7_excl_183 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 183 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_183
  have heq : lv_n7_m5_7.getD 183 [] = ref7_cols_183 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_183) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_184 : List ℕ := [0, 0, 1, 3, 6, 7, 10]
private def ref7_rows_184 : List ℕ := [44, 120, 48, 64, 0]
private def ref7_ops_184 : List ℕ := [503, 1, 499, 0, 4, 8, 12, 17, 239, 0, 4, 8, 13, 107, 0, 4, 9, 39, 1, 3, 0, 5, 23, 0, 4, 8, 12, 16, 8, 12, 16, 4, 8, 12, 16, 12, 16, 16, 4, 8, 12, 17, 423, 1, 239, 0, 4, 8, 13, 107, 0, 4, 9, 39, 1, 3, 0, 5, 23, 0, 4, 8, 12, 16, 8, 12, 16, 4, 8, 12, 16, 12, 16, 16, 4, 8, 13, 175, 1, 43, 0, 4, 187, 0, 4, 8, 12, 17, 2215, 0, 4, 8, 13, 2291, 0, 4, 8, 12, 16, 16, 12, 16, 4, 9, 131, 1, 43, 0, 4, 8, 12, 16, 4, 8, 12, 16, 12, 16, 16]
theorem ref7_chk_184 : checkColsMatchRows 7 5 ref7_cols_184 ref7_rows_184 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_184 ref7_ops_184 = true := by decide +kernel
theorem ref7_excl_184 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 184 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_184
  have heq : lv_n7_m5_7.getD 184 [] = ref7_cols_184 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_184) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_185 : List ℕ := [0, 0, 1, 3, 6, 7, 11]
private def ref7_rows_185 : List ℕ := [108, 120, 48, 64, 0]
private def ref7_ops_185 : List ℕ := [499, 1, 503, 0, 4, 8, 12, 17, 423, 0, 4, 8, 13, 1531, 0, 5, 3523, 0, 4, 8, 13, 3571, 1, 3947, 0, 4, 9, 1915, 0, 5, 1647, 0, 4, 8, 12, 17, 1015, 0, 4, 9, 1775, 0, 4, 8, 12, 16, 12, 16, 8, 12, 16, 12, 16, 4, 8, 12, 16, 16, 8, 12, 16, 16, 4, 8, 12, 17, 239, 1, 423, 0, 4, 8, 13, 1531, 0, 5, 3523, 0, 4, 8, 13, 3571, 1, 3947, 0, 4, 9, 1915, 0, 5, 1647, 0, 4, 8, 12, 17, 1015, 0, 4, 9, 1775, 0, 4, 8, 12, 16, 12, 16, 8, 12, 16, 12, 16, 4, 8, 12, 16, 16, 8, 12, 16, 16, 4, 8, 13, 107, 0, 4, 9, 39, 0, 4, 8, 12, 16, 12, 16, 16]
theorem ref7_chk_185 : checkColsMatchRows 7 5 ref7_cols_185 ref7_rows_185 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_185 ref7_ops_185 = true := by decide +kernel
theorem ref7_excl_185 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 185 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_185
  have heq : lv_n7_m5_7.getD 185 [] = ref7_cols_185 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_185) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_186 : List ℕ := [0, 0, 1, 3, 6, 10, 12]
private def ref7_rows_186 : List ℕ := [12, 56, 80, 96, 0]
private def ref7_ops_186 : List ℕ := [507, 1, 2547, 0, 4, 9, 2799, 0, 4, 8, 12, 16, 12, 16, 4, 8, 12, 17, 239, 1, 423, 0, 5, 451, 0, 5, 107, 0, 4, 9, 387, 0, 4, 9, 267, 0, 4, 8, 15, 0, 5, 27, 1, 2051, 0, 4, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16, 16, 13, 267, 0, 4, 15, 0, 5, 27, 1, 2051, 0, 4, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16, 12, 16, 16, 13, 387, 0, 4, 9, 267, 0, 4, 8, 15, 0, 5, 27, 1, 2051, 0, 4, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16, 16, 13, 267, 0, 4, 15, 0, 5, 27, 1, 2051, 0, 4, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16, 12, 16, 16, 16, 8, 12, 16, 8, 12, 16, 4, 8, 12, 16]
theorem ref7_chk_186 : checkColsMatchRows 7 5 ref7_cols_186 ref7_rows_186 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_186 ref7_ops_186 = true := by decide +kernel
theorem ref7_excl_186 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 186 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_186
  have heq : lv_n7_m5_7.getD 186 [] = ref7_cols_186 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_186) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_187 : List ℕ := [0, 0, 1, 3, 6, 10, 13]
private def ref7_rows_187 : List ℕ := [76, 56, 80, 96, 0]
private def ref7_ops_187 : List ℕ := [1899, 0, 5, 1775, 0, 4, 8, 12, 16, 8, 12, 16]
theorem ref7_chk_187 : checkColsMatchRows 7 5 ref7_cols_187 ref7_rows_187 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_187 ref7_ops_187 = true := by decide +kernel
theorem ref7_excl_187 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 187 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_187
  have heq : lv_n7_m5_7.getD 187 [] = ref7_cols_187 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_187) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_188 : List ℕ := [0, 0, 1, 3, 6, 11, 11]
private def ref7_rows_188 : List ℕ := [108, 120, 16, 96, 0]
private def ref7_ops_188 : List ℕ := [39, 0, 4, 9, 107, 0, 4, 8, 13, 119, 0, 4, 8, 12, 17, 123, 0, 4, 8, 12, 17, 3, 1, 23, 0, 11, 0, 4, 8, 13, 1039, 0, 4, 9, 1307, 0, 4, 8, 12, 17, 3331, 0, 4, 8, 12, 16, 12, 16, 16, 8, 12, 16, 5, 23, 19, 0, 4, 8, 13, 527, 1, 1039, 0, 4, 9, 1307, 0, 4, 8, 12, 17, 3331, 0, 4, 8, 12, 16, 12, 16, 4, 8, 12, 16, 16, 4, 8, 12, 16, 8, 12, 16, 17, 239, 1, 503, 0, 4, 8, 12, 16, 4, 8, 12, 16, 3, 1, 23, 0, 11, 0, 4, 8, 13, 1039, 0, 4, 9, 1307, 0, 4, 8, 12, 17, 3331, 0, 4, 8, 12, 16, 12, 16, 16, 8, 12, 16, 5, 23, 19, 0, 4, 8, 13, 527, 1, 1039, 0, 4, 9, 1307, 0, 4, 8, 12, 17, 3331, 0, 4, 8, 12, 16, 12, 16, 4, 8, 12, 16, 16, 4, 8, 12, 16, 8, 12, 16, 16]
theorem ref7_chk_188 : checkColsMatchRows 7 5 ref7_cols_188 ref7_rows_188 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_188 ref7_ops_188 = true := by decide +kernel
theorem ref7_excl_188 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 188 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_188
  have heq : lv_n7_m5_7.getD 188 [] = ref7_cols_188 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_188) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

private def ref7_cols_189 : List ℕ := [0, 0, 1, 3, 6, 11, 12]
private def ref7_rows_189 : List ℕ := [44, 56, 80, 96, 0]
private def ref7_ops_189 : List ℕ := [1039, 0, 4, 1043, 1, 535, 0, 4, 8, 13, 515, 0, 5, 1563, 0, 4, 8, 12, 17, 3591, 0, 5, 519, 0, 5, 3587, 0, 5, 2799, 0, 4, 2547, 1, 507, 0, 4, 8, 12, 17, 423, 0, 5, 2551, 0, 4, 8, 13, 3523, 0, 5, 451, 0, 5, 3495, 0, 5, 239, 527, 3311, 3599, 1959, 1, 7330, 1899, 0, 5, 68422, 12454, 1015, 0, 4, 8, 12, 16, 8, 12, 16, 5, 68422, 12454, 1523, 1, 7330, 1015, 0, 4, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16, 4, 8, 12, 16, 4, 8, 12, 16, 4, 8, 12, 16, 4, 8, 12, 16, 8, 12, 16, 8, 12, 16, 8, 12, 16, 16, 8, 12, 16, 4, 8, 12, 16, 12, 16, 8, 12, 16, 8, 12, 16, 8, 12, 16, 8, 12, 16, 16, 4, 8, 12, 16, 12, 16]
theorem ref7_chk_189 : checkColsMatchRows 7 5 ref7_cols_189 ref7_rows_189 && checkMatrixWith 7 5 lows_n7_m5 vMask_n7_m5 initP_n7_m5 ref7_rows_189 ref7_ops_189 = true := by decide +kernel
theorem ref7_excl_189 : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD 189 []) := by
  have h := (Bool.and_eq_true _ _).mp ref7_chk_189
  have heq : lv_n7_m5_7.getD 189 [] = ref7_cols_189 := by decide +kernel
  rw [heq]
  refine prefixExcluded_of_checkMatrix (ops := ref7_ops_189) h.1 ?_
  rw [← checkMatrixWith_eq 7 5 5 lows_n7_m5_eq vMask_n7_m5_eq initP_n7_m5_eq]
  exact of_decide_eq_true h.2

public theorem ref7_range_4 (idx : ℕ) (hlo : 152 ≤ idx) (hhi : idx < 190) : PrefixExcluded 7 5 5 (lv_n7_m5_7.getD idx []) := by
  have hcases : idx = 152 ∨ idx = 153 ∨ idx = 154 ∨ idx = 155 ∨ idx = 156 ∨ idx = 157 ∨ idx = 158 ∨ idx = 159 ∨ idx = 160 ∨ idx = 161 ∨ idx = 162 ∨ idx = 163 ∨ idx = 164 ∨ idx = 165 ∨ idx = 166 ∨ idx = 167 ∨ idx = 168 ∨ idx = 169 ∨ idx = 170 ∨ idx = 171 ∨ idx = 172 ∨ idx = 173 ∨ idx = 174 ∨ idx = 175 ∨ idx = 176 ∨ idx = 177 ∨ idx = 178 ∨ idx = 179 ∨ idx = 180 ∨ idx = 181 ∨ idx = 182 ∨ idx = 183 ∨ idx = 184 ∨ idx = 185 ∨ idx = 186 ∨ idx = 187 ∨ idx = 188 ∨ idx = 189 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ref7_excl_152
  · exact ref7_excl_153
  · exact ref7_excl_154
  · exact ref7_excl_155
  · exact ref7_excl_156
  · exact ref7_excl_157
  · exact ref7_excl_158
  · exact ref7_excl_159
  · exact ref7_excl_160
  · exact ref7_excl_161
  · exact ref7_excl_162
  · exact ref7_excl_163
  · exact ref7_excl_164
  · exact ref7_excl_165
  · exact ref7_excl_166
  · exact ref7_excl_167
  · exact ref7_excl_168
  · exact ref7_excl_169
  · exact ref7_excl_170
  · exact ref7_excl_171
  · exact ref7_excl_172
  · exact ref7_excl_173
  · exact ref7_excl_174
  · exact ref7_excl_175
  · exact ref7_excl_176
  · exact ref7_excl_177
  · exact ref7_excl_178
  · exact ref7_excl_179
  · exact ref7_excl_180
  · exact ref7_excl_181
  · exact ref7_excl_182
  · exact ref7_excl_183
  · exact ref7_excl_184
  · exact ref7_excl_185
  · exact ref7_excl_186
  · exact ref7_excl_187
  · exact ref7_excl_188
  · exact ref7_excl_189

end Hypercube110a
