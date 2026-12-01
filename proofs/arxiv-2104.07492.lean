import OMAStatements.S_arxiv_2104_07492
import Mathlib

namespace OMA.PNoise

theorem sum_le_card {n : ℕ} (f : Fin (n + 1) → ℝ) (b : ℝ) (h : ∀ i, f i ≤ b) :
    ∑ i, f i ≤ ((n : ℝ) + 1) * b := by
  calc ∑ i, f i ≤ ∑ _i : Fin (n + 1), b := Finset.sum_le_sum (fun i _ => h i)
    _ = ((n : ℝ) + 1) * b := by simp

end OMA.PNoise

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_07492.main := by
  intro ι eigen q n a₀ a he hanti hq
  unfold OMA.S_arxiv_2104_07492.Comparable at hq
  obtain ⟨c, C, hc, hcC⟩ := hq
  have hlt : ∀ i, a i < a₀ := fun i => by
    have := hanti (Fin.succ_pos i)
    simpa using this
  have hn : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  set ε : ℝ := c / (2 * ((n : ℝ) + 1)) with hε
  have hεpos : 0 < ε := div_pos hc hn
  have hepos : ∀ k, 0 < eigen k := fun k => lt_of_lt_of_le one_pos (he k)
  have hpow : ∀ k i, eigen k ^ a i ≤ eigen k ^ a₀ := fun k i =>
    Real.rpow_le_rpow_of_exponent_le (he k) (hlt i).le
  have hsum_le : ∀ k, ∑ i, ε * eigen k ^ a i ≤ ((n : ℝ) + 1) * (ε * eigen k ^ a₀) := by
    intro k
    exact OMA.PNoise.sum_le_card _ _ (fun i => mul_le_mul_of_nonneg_left (hpow k i) hεpos.le)
  have hsum_nn : ∀ k, 0 ≤ ∑ i, ε * eigen k ^ a i := fun k =>
    Finset.sum_nonneg (fun i _ => mul_nonneg hεpos.le (Real.rpow_nonneg (hepos k).le _))
  have hkey : ∀ k, ((n : ℝ) + 1) * (ε * eigen k ^ a₀) = c / 2 * eigen k ^ a₀ := by
    intro k
    rw [hε]
    field_simp
  have hrad : ∀ k, c / 2 * eigen k ^ a₀ ≤ (q k)^2 - ∑ i, ε * eigen k ^ a i := by
    intro k
    have h1 := (hcC k).1
    have h2 := hsum_le k
    rw [hkey] at h2
    linarith
  have hrad_nn : ∀ k, 0 ≤ (q k)^2 - ∑ i, ε * eigen k ^ a i := fun k =>
    le_trans (mul_nonneg (by linarith) (Real.rpow_nonneg (hepos k).le _)) (hrad k)
  have hnoise : ∀ k i, Real.sqrt (ε * eigen k ^ a i) ^ 2 = ε * eigen k ^ a i := fun k i =>
    Real.sq_sqrt (mul_nonneg hεpos.le (Real.rpow_nonneg (hepos k).le _))
  refine ⟨fun k => Real.sqrt ((q k)^2 - ∑ i, ε * eigen k ^ a i),
    fun i k => Real.sqrt (ε * eigen k ^ a i), ?_, ?_, ?_⟩
  · unfold OMA.S_arxiv_2104_07492.Comparable
    refine ⟨c / 2, C, by linarith, fun k => ?_⟩
    rw [Real.sq_sqrt (hrad_nn k)]
    refine ⟨hrad k, ?_⟩
    have := (hcC k).2
    have := hsum_nn k
    linarith
  · intro i
    unfold OMA.S_arxiv_2104_07492.Comparable
    refine ⟨ε, ε, hεpos, fun k => ?_⟩
    rw [hnoise k i]
    exact ⟨le_rfl, le_rfl⟩
  · intro k
    rw [Real.sq_sqrt (hrad_nn k)]
    simp only [hnoise k]
    ring
