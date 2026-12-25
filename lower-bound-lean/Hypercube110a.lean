module
/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file ../LICENSE.
-/

public import Hypercube110a.CertSmall
public import Hypercube110a.Cert5
public import Hypercube110a.Cert7Refute0
public import Hypercube110a.Cert7Refute1
public import Hypercube110a.Cert7Refute2
public import Hypercube110a.Cert7Refute3
public import Hypercube110a.Cert7Refute4
public import Hypercube110a.Cert7Refute5
public import Hypercube110a.Cert7TransA
public import Hypercube110a.Cert7Trans5
public import Hypercube110a.Cert7Trans6a
public import Hypercube110a.Cert7Trans6b

namespace Hypercube110a

private theorem excl_n7_m5_7 : ∀ pref ∈ lv_n7_m5_7, PrefixExcluded 7 5 5 pref := by
  intro pref hpref
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hpref
  have hlen : lv_n7_m5_7.length = 228 := by decide +kernel
  have hget : lv_n7_m5_7[idx] = lv_n7_m5_7.getD idx [] := by
    simp [List.getD_eq_getElem?_getD, hidx]
  rw [hget]
  by_cases h0 : idx < 38
  · exact ref7_range_0 idx (Nat.zero_le _) h0
  · by_cases h1 : idx < 76
    · exact ref7_range_1 idx (by omega) h1
    · by_cases h2 : idx < 114
      · exact ref7_range_2 idx (by omega) h2
      · by_cases h3 : idx < 152
        · exact ref7_range_3 idx (by omega) h3
        · by_cases h4 : idx < 190
          · exact ref7_range_4 idx (by omega) h4
          · exact ref7_range_5 idx (by omega) (by omega)

private theorem excl_n7_m5_6 : ∀ pref ∈ lv_n7_m5_6, PrefixExcluded 7 5 5 pref := by
  have hlen : ∀ pref ∈ lv_n7_m5_6, pref.length = 6 := by decide +kernel
  have hpt : ∀ t : ℕ, t < lv_n7_m5_6.length * (1 <<< (5 - 1)) →
      let half := 1 <<< (5 - 1)
      ∃ (canIdx : ℕ) (rp : List ℕ) (base : ℕ) (cp : List ℕ) (cf : ℕ),
        checkOneTrans 5 6 lv_n7_m5_7 (lv_n7_m5_6.getD (t / half) []) (t % half) canIdx rp base cp cf = true := by
    intro t ht
    have hsz : lv_n7_m5_6.length * (1 <<< (5 - 1)) = 1616 := by decide +kernel
    rw [hsz] at ht
    by_cases h0 : t < 101
    · exact tr7_pt_d6_0 t (by omega) h0
    ·
      by_cases h1 : t < 202
      · exact tr7_pt_d6_1 t (by omega) h1
      ·
        by_cases h2 : t < 303
        · exact tr7_pt_d6_2 t (by omega) h2
        ·
          by_cases h3 : t < 404
          · exact tr7_pt_d6_3 t (by omega) h3
          ·
            by_cases h4 : t < 505
            · exact tr7_pt_d6_4 t (by omega) h4
            ·
              by_cases h5 : t < 606
              · exact tr7_pt_d6_5 t (by omega) h5
              ·
                by_cases h6 : t < 707
                · exact tr7_pt_d6_6 t (by omega) h6
                ·
                  by_cases h7 : t < 808
                  · exact tr7_pt_d6_7 t (by omega) h7
                  ·
                    by_cases h8 : t < 909
                    · exact tr7_pt_d6_8 t (by omega) h8
                    ·
                      by_cases h9 : t < 1010
                      · exact tr7_pt_d6_9 t (by omega) h9
                      ·
                        by_cases h10 : t < 1111
                        · exact tr7_pt_d6_10 t (by omega) h10
                        ·
                          by_cases h11 : t < 1212
                          · exact tr7_pt_d6_11 t (by omega) h11
                          ·
                            by_cases h12 : t < 1313
                            · exact tr7_pt_d6_12 t (by omega) h12
                            ·
                              by_cases h13 : t < 1414
                              · exact tr7_pt_d6_13 t (by omega) h13
                              ·
                                by_cases h14 : t < 1515
                                · exact tr7_pt_d6_14 t (by omega) h14
                                ·
                                  exact tr7_pt_d6_15 t (by omega) ht
  have hsi := prefixExcluded_of_pointwise_trans (by omega : 1 ≤ 5) (by omega : 6 + 1 ≤ 7) (by omega) hlen excl_n7_m5_7 hpt
  intro pref hpref
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hpref
  simpa [List.getD_eq_getElem?_getD, hidx] using hsi idx hidx

private theorem excl_n7_m5_5 : ∀ pref ∈ lv_n7_m5_5, PrefixExcluded 7 5 5 pref := by
  have hlen : ∀ pref ∈ lv_n7_m5_5, pref.length = 5 := by decide +kernel
  have hpt : ∀ t : ℕ, t < lv_n7_m5_5.length * (1 <<< (5 - 1)) →
      let half := 1 <<< (5 - 1)
      ∃ (canIdx : ℕ) (rp : List ℕ) (base : ℕ) (cp : List ℕ) (cf : ℕ),
        checkOneTrans 5 5 lv_n7_m5_6 (lv_n7_m5_5.getD (t / half) []) (t % half) canIdx rp base cp cf = true := by
    intro t ht
    have hsz : lv_n7_m5_5.length * (1 <<< (5 - 1)) = 624 := by decide +kernel
    rw [hsz] at ht
    by_cases h0 : t < 104
    · exact tr7_pt_d5_0 t (by omega) h0
    ·
      by_cases h1 : t < 208
      · exact tr7_pt_d5_1 t (by omega) h1
      ·
        by_cases h2 : t < 312
        · exact tr7_pt_d5_2 t (by omega) h2
        ·
          by_cases h3 : t < 416
          · exact tr7_pt_d5_3 t (by omega) h3
          ·
            by_cases h4 : t < 520
            · exact tr7_pt_d5_4 t (by omega) h4
            ·
              exact tr7_pt_d5_5 t (by omega) ht
  have hsi := prefixExcluded_of_pointwise_trans (by omega : 1 ≤ 5) (by omega : 5 + 1 ≤ 7) (by omega) hlen excl_n7_m5_6 hpt
  intro pref hpref
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hpref
  simpa [List.getD_eq_getElem?_getD, hidx] using hsi idx hidx

private theorem excl_n7_m5_4 : ∀ pref ∈ lv_n7_m5_4, PrefixExcluded 7 5 5 pref := by
  have hlen : ∀ pref ∈ lv_n7_m5_4, pref.length = 4 := by decide +kernel
  have hpt : ∀ t : ℕ, t < lv_n7_m5_4.length * (1 <<< (5 - 1)) →
      let half := 1 <<< (5 - 1)
      ∃ (canIdx : ℕ) (rp : List ℕ) (base : ℕ) (cp : List ℕ) (cf : ℕ),
        checkOneTrans 5 4 lv_n7_m5_5 (lv_n7_m5_4.getD (t / half) []) (t % half) canIdx rp base cp cf = true := by
    intro t ht
    have hsz : lv_n7_m5_4.length * (1 <<< (5 - 1)) = 288 := by decide +kernel
    rw [hsz] at ht
    by_cases h0 : t < 144
    · exact tr7_pt_d4_0 t (by omega) h0
    ·
      exact tr7_pt_d4_1 t (by omega) ht
  have hsi := prefixExcluded_of_pointwise_trans (by omega : 1 ≤ 5) (by omega : 4 + 1 ≤ 7) (by omega) hlen excl_n7_m5_5 hpt
  intro pref hpref
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hpref
  simpa [List.getD_eq_getElem?_getD, hidx] using hsi idx hidx

private theorem excl_n7_m5_3 : ∀ pref ∈ lv_n7_m5_3, PrefixExcluded 7 5 5 pref := by
  have hlen : ∀ pref ∈ lv_n7_m5_3, pref.length = 3 := by decide +kernel
  have hpt : ∀ t : ℕ, t < lv_n7_m5_3.length * (1 <<< (5 - 1)) →
      let half := 1 <<< (5 - 1)
      ∃ (canIdx : ℕ) (rp : List ℕ) (base : ℕ) (cp : List ℕ) (cf : ℕ),
        checkOneTrans 5 3 lv_n7_m5_4 (lv_n7_m5_3.getD (t / half) []) (t % half) canIdx rp base cp cf = true := by
    intro t ht
    have hsz : lv_n7_m5_3.length * (1 <<< (5 - 1)) = 96 := by decide +kernel
    rw [hsz] at ht
    exact tr7_pt_d3_0 t (Nat.zero_le _) ht
  have hsi := prefixExcluded_of_pointwise_trans (by omega : 1 ≤ 5) (by omega : 3 + 1 ≤ 7) (by omega) hlen excl_n7_m5_4 hpt
  intro pref hpref
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hpref
  simpa [List.getD_eq_getElem?_getD, hidx] using hsi idx hidx

private theorem excl_n7_m5_2 : ∀ pref ∈ lv_n7_m5_2, PrefixExcluded 7 5 5 pref := by
  have hlen : ∀ pref ∈ lv_n7_m5_2, pref.length = 2 := by decide +kernel
  have hpt : ∀ t : ℕ, t < lv_n7_m5_2.length * (1 <<< (5 - 1)) →
      let half := 1 <<< (5 - 1)
      ∃ (canIdx : ℕ) (rp : List ℕ) (base : ℕ) (cp : List ℕ) (cf : ℕ),
        checkOneTrans 5 2 lv_n7_m5_3 (lv_n7_m5_2.getD (t / half) []) (t % half) canIdx rp base cp cf = true := by
    intro t ht
    have hsz : lv_n7_m5_2.length * (1 <<< (5 - 1)) = 48 := by decide +kernel
    rw [hsz] at ht
    exact tr7_pt_d2_0 t (Nat.zero_le _) ht
  have hsi := prefixExcluded_of_pointwise_trans (by omega : 1 ≤ 5) (by omega : 2 + 1 ≤ 7) (by omega) hlen excl_n7_m5_3 hpt
  intro pref hpref
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hpref
  simpa [List.getD_eq_getElem?_getD, hidx] using hsi idx hidx

private theorem excl_n7_m5_1 : ∀ pref ∈ lv_n7_m5_1, PrefixExcluded 7 5 5 pref := by
  have hlen : ∀ pref ∈ lv_n7_m5_1, pref.length = 1 := by decide +kernel
  have hpt : ∀ t : ℕ, t < lv_n7_m5_1.length * (1 <<< (5 - 1)) →
      let half := 1 <<< (5 - 1)
      ∃ (canIdx : ℕ) (rp : List ℕ) (base : ℕ) (cp : List ℕ) (cf : ℕ),
        checkOneTrans 5 1 lv_n7_m5_2 (lv_n7_m5_1.getD (t / half) []) (t % half) canIdx rp base cp cf = true := by
    intro t ht
    have hsz : lv_n7_m5_1.length * (1 <<< (5 - 1)) = 16 := by decide +kernel
    rw [hsz] at ht
    exact tr7_pt_d1_0 t (Nat.zero_le _) ht
  have hsi := prefixExcluded_of_pointwise_trans (by omega : 1 ≤ 5) (by omega : 1 + 1 ≤ 7) (by omega) hlen excl_n7_m5_2 hpt
  intro pref hpref
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hpref
  simpa [List.getD_eq_getElem?_getD, hidx] using hsi idx hidx

private theorem excl_n7_m5_0 : ∀ pref ∈ lv_n7_m5_0, PrefixExcluded 7 5 5 pref := by
  have hlen : ∀ pref ∈ lv_n7_m5_0, pref.length = 0 := by decide +kernel
  have hpt : ∀ t : ℕ, t < lv_n7_m5_0.length * (1 <<< (5 - 1)) →
      let half := 1 <<< (5 - 1)
      ∃ (canIdx : ℕ) (rp : List ℕ) (base : ℕ) (cp : List ℕ) (cf : ℕ),
        checkOneTrans 5 0 lv_n7_m5_1 (lv_n7_m5_0.getD (t / half) []) (t % half) canIdx rp base cp cf = true := by
    intro t ht
    have hsz : lv_n7_m5_0.length * (1 <<< (5 - 1)) = 16 := by decide +kernel
    rw [hsz] at ht
    exact tr7_pt_d0_0 t (Nat.zero_le _) ht
  have hsi := prefixExcluded_of_pointwise_trans (by omega : 1 ≤ 5) (by omega : 0 + 1 ≤ 7) (by omega) hlen excl_n7_m5_1 hpt
  intro pref hpref
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hpref
  simpa [List.getD_eq_getElem?_getD, hidx] using hsi idx hidx


/-- Lower bound `S(7) ≥ 6`: no 5 affine hyperplanes in `ℝ⁷` slice all edges of `[-1, 1]⁷`. -/
public theorem not_coversCube_7_5 : ¬ CoversCube 7 5 := by
  have h21 : ¬ CoversCube 2 1 := not_coversCube_n2_m1 not_coversCube_one_zero
  have h32 : ¬ CoversCube 3 2 := not_coversCube_n3_m2 h21
  have h43 : ¬ CoversCube 4 3 := not_coversCube_n4_m3 h32
  have h54 : ¬ CoversCube 5 4 := not_coversCube_n5_m4 h43
  exact not_coversCube_of_prefixExcluded_nil (n := 7) (m := 5) (k := 5)
    (by omega) (by omega) h54 (excl_n7_m5_0 [] (by decide))

end Hypercube110a
