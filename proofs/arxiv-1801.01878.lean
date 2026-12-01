import OMAStatements.S_arxiv_1801_01878
import Mathlib

namespace OMA.PFilter4b

open PowerSeries

lemma I_zpow_emod (m : ℤ) : Complex.I ^ m = Complex.I ^ (m % 4) := by
  conv_lhs => rw [← Int.mul_ediv_add_emod m 4, zpow_add₀ Complex.I_ne_zero, zpow_mul]
  have h4 : Complex.I ^ (4 : ℤ) = 1 := by
    rw [zpow_ofNat]
    exact Complex.I_pow_four
  rw [h4, one_zpow, one_mul]

lemma sum_eq (j : ℤ) :
    (∑ k ∈ Finset.range 4, (Complex.I ^ j) ^ k) = if j % 4 = 0 then 4 else 0 := by
  rw [I_zpow_emod j]
  have h0 : 0 ≤ j % 4 := Int.emod_nonneg _ (by norm_num)
  have h4 : j % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
  generalize j % 4 = t at h0 h4 ⊢
  interval_cases t
  · simp
  · simp [Finset.sum_range_succ, Complex.I_sq, Complex.I_pow_three]
  · norm_num [Finset.sum_range_succ, Complex.I_sq, Complex.I_pow_three]
  · simp [Finset.sum_range_succ, pow_succ, Complex.I_mul_I]

lemma scalar (k n : ℕ) (α : ℤ) :
    Complex.I ^ (-α * (k : ℤ)) / 4 * (Complex.I ^ k) ^ n =
      (Complex.I ^ ((n : ℤ) - α)) ^ k / 4 := by
  rw [← zpow_natCast (Complex.I ^ ((n : ℤ) - α)) k, ← zpow_mul, ← pow_mul,
    ← zpow_natCast Complex.I (k * n), div_mul_eq_mul_div, ← zpow_add₀ Complex.I_ne_zero]
  congr 2
  push_cast
  ring

end OMA.PFilter4b

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_arxiv_1801_01878.main := by
  intro R _ _ ψ α
  ext n
  simp only [map_sum, coeff_C_mul, coeff_rescale, coeff_mk]
  have key : ∀ k ∈ Finset.range 4, algebraMap ℂ R (Complex.I ^ (-α * (k : ℤ)) / 4) *
      ((algebraMap ℂ R (Complex.I ^ k)) ^ n * coeff n ψ) =
      algebraMap ℂ R ((Complex.I ^ ((n : ℤ) - α)) ^ k / 4) * coeff n ψ := by
    intro k _
    rw [← map_pow, ← mul_assoc, ← map_mul, OMA.PFilter4b.scalar]
  rw [Finset.sum_congr rfl key, ← Finset.sum_mul, ← map_sum, ← Finset.sum_div,
    OMA.PFilter4b.sum_eq]
  have hiff : ((n : ℤ) - α) % 4 = 0 ↔ (n : ℤ) ≡ α [ZMOD 4] := by
    rw [Int.ModEq]
    omega
  by_cases h : ((n : ℤ) - α) % 4 = 0
  · rw [if_pos h, if_pos (hiff.mp h)]
    norm_num
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
    simp
