import OMAStatements.S_arxiv_2302_02839
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_02839.main := by
  intro σ α hσ hα hD y
  have hσpos : (0:ℝ) < σ := by linarith
  have hσne : σ ≠ 0 := hσpos.ne'
  have hDne : α + (1 - α) * σ ^ 2 ≠ 0 := hD.ne'
  have hsD : 0 < Real.sqrt (α + (1 - α) * σ ^ 2) := Real.sqrt_pos.mpr hD
  have hs : 0 < OMA.S_arxiv_2302_02839.adjustedSD σ α := div_pos hσpos hsD
  have hs2 : OMA.S_arxiv_2302_02839.adjustedSD σ α ^ 2 = σ ^ 2 / (α + (1 - α) * σ ^ 2) := by
    unfold OMA.S_arxiv_2302_02839.adjustedSD
    rw [div_pow, Real.sq_sqrt hD.le]
  set s := OMA.S_arxiv_2302_02839.adjustedSD σ α with hs_def
  have hpow : σ ^ α * (1 / σ) ^ α = 1 := by
    rw [← Real.mul_rpow hσpos.le (by positivity), mul_one_div_cancel hσne, Real.one_rpow]
  have hdr : OMA.S_arxiv_2302_02839.densityRatio σ y ^ α =
      (1 / σ) ^ α * Real.exp ((1 / 2 - 1 / (2 * σ ^ 2)) * y ^ 2 * α) := by
    unfold OMA.S_arxiv_2302_02839.densityRatio
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
  unfold ProbabilityTheory.gaussianPDFReal
  rw [Real.coe_toNNReal (s ^ 2) (sq_nonneg s)]
  simp only [NNReal.coe_one, sub_zero, mul_one]
  have hexp : Real.exp (-y ^ 2 / (2 * s ^ 2)) =
      Real.exp ((1 / 2 - 1 / (2 * σ ^ 2)) * y ^ 2 * α) * Real.exp (-y ^ 2 / 2) := by
    rw [← Real.exp_add, hs2]
    congr 1
    field_simp
    ring
  have hsq : Real.sqrt (2 * Real.pi * s ^ 2) = Real.sqrt (2 * Real.pi) * s := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
  rw [hexp, hsq, hdr]
  have h2 : 0 < Real.sqrt (2 * Real.pi) := by positivity
  linear_combination (s⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
    Real.exp ((1 / 2 - 1 / (2 * σ ^ 2)) * y ^ 2 * α) * Real.exp (-y ^ 2 / 2)) * hpow
