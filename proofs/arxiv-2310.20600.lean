import OMAStatements.S_arxiv_2310_20600
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_20600.main := by
  intro ι S q e hq he
  have h1 : (∏ i ∈ S, q i ^ e i) * (∏ i ∈ S, (1 + 1 / q i)) / 2 ^ S.card
      = ∏ i ∈ S, (q i ^ e i * (1 + 1 / q i) / 2) := by
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const]
  have h2 : (3 / 2 : ℚ) ^ S.card = ∏ _i ∈ S, (3 / 2 : ℚ) := by
    rw [Finset.prod_const]
  rw [ge_iff_le, h1, h2]
  apply Finset.prod_le_prod
  · intro i _
    norm_num
  · intro i hi
    have hqi := hq i hi
    have hei := he i hi
    have hpos : 0 < q i := by linarith
    have hpow : q i ≤ q i ^ e i := le_self_pow₀ (by linarith) (by omega)
    have h3 : 0 ≤ 1 + 1 / q i := by positivity
    have h4 : q i * (1 + 1 / q i) = q i + 1 := by
      field_simp
    have h5 : q i * (1 + 1 / q i) ≤ q i ^ e i * (1 + 1 / q i) :=
      mul_le_mul_of_nonneg_right hpow h3
    linarith
