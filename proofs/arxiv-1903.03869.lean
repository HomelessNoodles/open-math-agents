import OMAStatements.S_arxiv_1903_03869
import Mathlib

namespace OMA.PFilter4

open PowerSeries

lemma I_pow_mod (m : ℕ) : Complex.I ^ m = Complex.I ^ (m % 4) := by
  conv_lhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

lemma sum_eq (j : ℕ) :
    (∑ k ∈ Finset.range 4, Complex.I ^ (k * j)) = if j % 4 = 0 then 4 else 0 := by
  have h : ∀ k : ℕ, Complex.I ^ (k * j) = Complex.I ^ (k * (j % 4)) := by
    intro k
    rw [I_pow_mod (k * j), I_pow_mod (k * (j % 4)), Nat.mul_mod k j, Nat.mul_mod k (j % 4),
      Nat.mod_mod]
  simp_rw [h]
  have ht : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize j % 4 = t at ht ⊢
  interval_cases t
  · simp
  · simp [Finset.sum_range_succ, Complex.I_sq, Complex.I_pow_three]
  · simp [Finset.sum_range_succ, Complex.I_sq]
  · simp [Finset.sum_range_succ, Complex.I_sq, Complex.I_pow_three]

end OMA.PFilter4

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_arxiv_1903_03869.main := by
  intro f r
  ext n
  simp only [map_sum, coeff_C_mul, coeff_rescale, coeff_mk]
  have key : ∀ s : ℕ, (∑ k ∈ Finset.range 4,
      Complex.I ^ (k * s) / 4 * ((Complex.I ^ k) ^ n * coeff n f)) =
      (∑ k ∈ Finset.range 4, Complex.I ^ (k * (n + s))) / 4 * coeff n f := by
    intro s
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← pow_mul, mul_add, pow_add]
    ring
  rw [key, OMA.PFilter4.sum_eq]
  have hiff : ((n : ℤ) + r) % 4 = 0 ↔ (n + (r % 4).toNat) % 4 = 0 := by omega
  by_cases h : ((n : ℤ) + r) % 4 = 0 <;> simp_all
