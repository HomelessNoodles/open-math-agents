import OMAStatements.S_arxiv_2610_02064
import Mathlib

namespace OMA.PHBDual

open InnerProductSpace

lemma summable_iff (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (b : HilbertBasis ℕ ℝ H) (a : ℕ → ℝ) :
    Summable (fun i => a i • toDual ℝ H (b i)) ↔ Summable (fun i => ‖a i‖ ^ 2) := by
  have h1 : (fun i => a i • toDual ℝ H (b i)) =
      fun i => (toDual ℝ H).toContinuousLinearEquiv (a i • b i) := by
    funext i
    simp
  rw [h1, ContinuousLinearEquiv.summable]
  exact b.orthonormal.orthogonalFamily.summable_iff_norm_sq_summable a

lemma measurableSet_summable :
    MeasurableSet {a : ℕ → ℝ | Summable (fun i => ‖a i‖ ^ 2)} := by
  have h : {a : ℕ → ℝ | Summable (fun i => ‖a i‖ ^ 2)} =
      (fun a : ℕ → ℝ => ∑' i, ((‖a i‖₊ ^ 2 : NNReal) : ENNReal)) ⁻¹' {⊤}ᶜ := by
    ext a
    show _ ↔ _ ≠ _
    rw [ENNReal.tsum_coe_ne_top_iff_summable_coe]
    simp
  rw [h]
  have hm : Measurable (fun a : ℕ → ℝ => ∑' i, ((‖a i‖₊ ^ 2 : NNReal) : ENNReal)) := by
    refine Measurable.tsum (fun i => ?_)
    fun_prop
  exact hm (measurableSet_singleton _).compl

end OMA.PHBDual

open InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_02064.main := by
  classical
  intro H _ _ _ _ _ b
  constructor
  · set S := {a : ℕ → ℝ | Summable (fun i => ‖a i‖ ^ 2)} with hS
    have hSm : MeasurableSet S := OMA.PHBDual.measurableSet_summable
    let F : ℕ → (ℕ → ℝ) → StrongDual ℝ H := fun n a =>
      if a ∈ S then ∑ i ∈ Finset.range n, a i • toDual ℝ H (b i) else 0
    have hF : ∀ n, Measurable (F n) := by
      intro n
      refine Measurable.ite hSm ?_ measurable_const
      apply Continuous.measurable
      fun_prop
    refine measurable_of_tendsto_metrizable hF ?_
    rw [tendsto_pi_nhds]
    intro a
    by_cases ha : a ∈ S
    · have hs : Summable (fun i => a i • toDual ℝ H (b i)) :=
        (OMA.PHBDual.summable_iff H b a).2 ha
      simp only [F, if_pos ha]
      exact hs.hasSum.tendsto_sum_nat
    · have hs : ¬ Summable (fun i => a i • toDual ℝ H (b i)) :=
        fun h => ha ((OMA.PHBDual.summable_iff H b a).1 h)
      simp only [F, if_neg ha]
      rw [tsum_eq_zero_of_not_summable hs]
      exact tendsto_const_nhds
  · intro φ
    obtain ⟨x, rfl⟩ := (toDual ℝ H).surjective φ
    have h2 := (ContinuousLinearEquiv.hasSum' (toDual ℝ H).toContinuousLinearEquiv).2
      (b.hasSum_repr x)
    have h3 : (fun i => (toDual ℝ H x) (b i) • toDual ℝ H (b i)) =
        fun i => (toDual ℝ H).toContinuousLinearEquiv (b.repr x i • b i) := by
      funext i
      rw [b.repr_apply_apply, toDual_apply_apply, real_inner_comm]
      simp
    rw [h3]
    exact h2.tsum_eq
