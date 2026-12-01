import OMAStatements.S_arxiv_1805_09873
import Mathlib

namespace OMA.PConcave

open OMA.S_arxiv_1805_09873

theorem exists_unique_min {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (K : Set E) (hne : K.Nonempty) (hc : IsClosed K) (hcv : Convex ℝ K)
    (y : E) : ∃! r, r ∈ K ∧ ∀ s ∈ K, ‖y - r‖ ^ 2 / 2 ≤ ‖y - s‖ ^ 2 / 2 := by
  obtain ⟨v, hvK, hv⟩ := exists_norm_eq_iInf_of_complete_convex hne hc.isComplete hcv y
  have hbdd : BddBelow (Set.range fun w : K => ‖y - (w : E)‖) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact norm_nonneg _
  have hmin : ∀ w ∈ K, ‖y - v‖ ≤ ‖y - w‖ := by
    intro w hw
    rw [hv]
    exact ciInf_le hbdd (⟨w, hw⟩ : K)
  refine ⟨v, ⟨hvK, fun s hs => ?_⟩, ?_⟩
  · have h1 := hmin s hs
    have h0 := norm_nonneg (y - v)
    nlinarith
  · rintro r ⟨hrK, hr⟩
    have hv' := (norm_eq_iInf_iff_real_inner_le_zero hcv hvK).1 hv r hrK
    have hr2 : ‖y - r‖ = ⨅ w : K, ‖y - w‖ := by
      apply le_antisymm
      · rw [← hv]
        have h1 := hr v hvK
        have h0 := norm_nonneg (y - v)
        have h2 := norm_nonneg (y - r)
        nlinarith
      · exact ciInf_le hbdd (⟨r, hrK⟩ : K)
    have hr' := (norm_eq_iInf_iff_real_inner_le_zero hcv hrK).1 hr2 v hvK
    have key : inner ℝ (v - r) (v - r) ≤ 0 := by
      have e1 : v - r = (y - r) - (y - v) := by abel
      have e2 : inner ℝ (y - v) (v - r) = - inner ℝ (y - v) (r - v) := by
        rw [← inner_neg_right, neg_sub]
      calc inner ℝ (v - r) (v - r) = inner ℝ ((y - r) - (y - v)) (v - r) := by rw [← e1]
        _ = inner ℝ (y - r) (v - r) - inner ℝ (y - v) (v - r) := inner_sub_left _ _ _
        _ ≤ 0 := by rw [e2]; linarith
    have := real_inner_self_nonpos.1 key
    exact (sub_eq_zero.1 this).symm

theorem concave_convex {n : ℕ} (x : Fin n → ℝ) : Convex ℝ (concaveValues x) := by
  intro r hr s hs a b ha hb _ i j k hij hjk
  have h1 := hr i j k hij hjk
  have h2 := hs i j k hij hjk
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

theorem concave_closed {n : ℕ} (x : Fin n → ℝ) : IsClosed (concaveValues x) := by
  have : concaveValues x = ⋂ i, ⋂ j, ⋂ k, ⋂ (_ : i < j), ⋂ (_ : j < k),
      {r : Sample n | (r k - r j) * (x j - x i) ≤ (r j - r i) * (x k - x j)} := by
    ext r
    simp [concaveValues]
  rw [this]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le ?_ ?_ <;> fun_prop

theorem zero_mem {n : ℕ} (x : Fin n → ℝ) : (0 : Sample n) ∈ concaveValues x := by
  intro i j k _ _
  simp

theorem coord_convex {n : ℕ} (k₀ : Fin n) : Convex ℝ {r : Sample n | r k₀ = 0} := by
  intro r hr s hs a b _ _ _
  have hr' : r k₀ = 0 := hr
  have hs' : s k₀ = 0 := hs
  show (a • r + b • s) k₀ = 0
  simp [hr', hs']

theorem coord_closed {n : ℕ} (k₀ : Fin n) : IsClosed {r : Sample n | r k₀ = 0} :=
  isClosed_eq (by fun_prop) (by fun_prop)

end OMA.PConcave

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_09873.main := by
  refine ⟨fun n x _ y => ?_, fun n x _ y k₀ => ?_⟩
  · exact OMA.PConcave.exists_unique_min _ ⟨0, OMA.PConcave.zero_mem x⟩
      (OMA.PConcave.concave_closed x) (OMA.PConcave.concave_convex x) y
  · exact OMA.PConcave.exists_unique_min
      (OMA.S_arxiv_1805_09873.concaveValues x ∩ {r | r k₀ = 0})
      ⟨0, OMA.PConcave.zero_mem x, by simp⟩
      ((OMA.PConcave.concave_closed x).inter (OMA.PConcave.coord_closed k₀))
      ((OMA.PConcave.concave_convex x).inter (OMA.PConcave.coord_convex k₀)) y
