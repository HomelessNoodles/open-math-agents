import OMAStatements.S_arxiv_2604_17599
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_17599.main := by
  intro p q hp hq hpq
  have h0 : 0 ≤ InnerProductGeometry.angle p q := InnerProductGeometry.angle_nonneg p q
  have hpi : InnerProductGeometry.angle p q ≤ Real.pi := InnerProductGeometry.angle_le_pi p q
  have hlaw :=
    InnerProductGeometry.norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_mul_norm_mul_norm_mul_cos_angle p q
  rw [hp, hq] at hlaw
  set θ := InnerProductGeometry.angle p q with hθ
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul, Real.cos_sq']; ring_nf
  have hsq : ‖p - q‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [sq, hlaw, hcos]; ring
  have hs0 : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hnorm : ‖p - q‖ = 2 * Real.sin (θ / 2) :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  have hne : 0 < ‖p - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hpq)
  have hθpos : 0 < θ := by
    rcases h0.lt_or_eq with h | h
    · exact h
    · have hs : Real.sin (θ / 2) = 0 := by rw [← h]; simp
      linarith
  rw [dist_eq_norm, hnorm]
  have := Real.sin_lt (by linarith : 0 < θ / 2)
  linarith
