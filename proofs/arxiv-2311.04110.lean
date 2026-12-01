import OMAStatements.S_arxiv_2311_04110
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_04110.main := by
  intro ζ hζ θ
  have h0 : ζ ≠ 0 := hζ.ne_zero (by norm_num)
  have hsum : ∑ i ∈ Finset.range 7, ζ ^ i = 0 := hζ.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum
  have hw : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ h0
  have h3 : ζ ^ 3 ≠ 0 := pow_ne_zero 3 h0
  have key : ζ ^ 3 * (θ ^ 3 + θ ^ 2 - 2 * θ - 1) = 0 := by
    simp only [θ]
    field_simp
    linear_combination hsum
  rcases mul_eq_zero.mp key with h | h
  · exact absurd h h3
  · exact h
