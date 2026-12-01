import OMAStatements.S_arxiv_2303_02564
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_02564.main := by
  intro β α hβ hα
  obtain ⟨hα0, hα1⟩ := hα
  have hgpos : 0 < OMA.S_arxiv_2303_02564.grading := by
    unfold OMA.S_arxiv_2303_02564.grading
    norm_num
  refine ⟨OMA.S_arxiv_2303_02564.grading * 3 / (β * α),
    div_pos (mul_pos hgpos (by norm_num)) (mul_pos hβ hα0), ?_⟩
  intro N ε hN _ hε hεN _ _
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (N : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < N))
  have hε1 : ε < 1 := lt_of_le_of_lt hεN hN1
  set s := (N : ℝ) * ε with hs
  have hspos : 0 < s := mul_pos hNpos hε
  have hs1 : s ≤ 1 := by
    calc (N : ℝ) * ε ≤ N * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hεN hNpos.le
      _ = 1 := mul_inv_cancel₀ hNpos.ne'
  have hA : 1 - 2 * (1 - ε) * (1 / 2 : ℝ) = ε := by ring
  have hB : 1 - 2 * (1 - ε) * (1 / 2 - (N : ℝ)⁻¹) = ε + 2 * (1 - ε) / N := by
    field_simp
    ring
  have hq : 0 < 2 * (1 - ε) / (N : ℝ) := div_pos (by linarith) hNpos
  have hpos2 : 0 < ε + 2 * (1 - ε) / N := by linarith
  set w := (ε + 2 * (1 - ε) / N) / ε with hw
  have hD : OMA.S_arxiv_2303_02564.xLayer ε β (1 / 2)
      - OMA.S_arxiv_2303_02564.xLayer ε β (1 / 2 - (N : ℝ)⁻¹)
      = OMA.S_arxiv_2303_02564.grading * ε / β * Real.log w := by
    unfold OMA.S_arxiv_2303_02564.xLayer
    rw [hA, hB, hw, Real.log_div hpos2.ne' hε.ne']
    ring
  have hw0 : 0 ≤ w := (div_pos hpos2 hε).le
  have hw3 : w ≤ 3 / s := by
    rw [hw, div_le_div_iff₀ hε hspos]
    have e : (ε + 2 * (1 - ε) / N) * s = ε * (s + 2 * (1 - ε)) := by
      rw [hs]
      field_simp
    rw [e]
    have : s + 2 * (1 - ε) ≤ 3 := by linarith
    nlinarith
  have hsα : 0 < s ^ α := Real.rpow_pos_of_pos hspos α
  have h33 : (3 : ℝ) ^ α ≤ 3 := by
    calc (3 : ℝ) ^ α ≤ 3 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
      _ = 3 := Real.rpow_one 3
  have hlog2 : Real.log w ≤ 3 / (α * s ^ α) := by
    calc Real.log w ≤ w ^ α / α := Real.log_le_rpow_div hw0 hα0
      _ ≤ (3 / s) ^ α / α :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow hw0 hw3 hα0.le) hα0.le
      _ = 3 ^ α / s ^ α / α := by rw [Real.div_rpow (by norm_num) hspos.le α]
      _ ≤ 3 / s ^ α / α := by gcongr
      _ = 3 / (α * s ^ α) := by
          field_simp
  have hR : ε ^ (1 - α) * (N : ℝ) ^ (-α) = ε / s ^ α := by
    rw [hs, Real.mul_rpow hNpos.le hε.le, Real.rpow_sub hε, Real.rpow_one,
      Real.rpow_neg hNpos.le]
    field_simp
  rw [hD, mul_assoc (OMA.S_arxiv_2303_02564.grading * 3 / (β * α)), hR]
  have hc : 0 ≤ OMA.S_arxiv_2303_02564.grading * ε / β := (div_pos (mul_pos hgpos hε) hβ).le
  calc OMA.S_arxiv_2303_02564.grading * ε / β * Real.log w
      ≤ OMA.S_arxiv_2303_02564.grading * ε / β * (3 / (α * s ^ α)) :=
        mul_le_mul_of_nonneg_left hlog2 hc
    _ = OMA.S_arxiv_2303_02564.grading * 3 / (β * α) * (ε / s ^ α) := by
        field_simp
