import OMAStatements.S_arxiv_2405_00947
import Mathlib

namespace OMA.PGradient

open scoped InnerProductSpace RealInnerProductSpace

theorem quad_grad {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (b : E → F) (S : E →L[ℝ] F) (S' : F → E) (T : F →ₗ[ℝ] F)
    (hT : ∀ u v, ⟪T u, v⟫ = ⟪u, T v⟫) (hS : ∀ u v, ⟪S u, v⟫ = ⟪u, S' v⟫) (x : E)
    (hb : HasFDerivAt b S x) :
    HasGradientAt (fun e => ⟪b e, T (b e)⟫) ((2:ℝ) • S' (T (b x))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hTb : HasFDerivAt (fun e => (LinearMap.toContinuousLinearMap T) (b e))
      ((LinearMap.toContinuousLinearMap T).comp S) x :=
    (LinearMap.toContinuousLinearMap T).hasFDerivAt.comp x hb
  have key := hb.inner ℝ hTb
  simp only [LinearMap.coe_toContinuousLinearMap'] at key
  refine key.congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    InnerProductSpace.toDual_apply_apply, LinearMap.coe_toContinuousLinearMap']
  have e1 : ⟪S' (T (b x)), h⟫ = ⟪S h, T (b x)⟫ := by
    rw [hS]; exact real_inner_comm _ _
  have e2 : ⟪b x, T (S h)⟫ = ⟪S h, T (b x)⟫ := by
    rw [← hT]; exact real_inner_comm _ _
  rw [real_inner_smul_left, e1, e2]
  ring

end OMA.PGradient

open scoped InnerProductSpace RealInnerProductSpace Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2405_00947.main := by
  intro m n L B₁ B₂ β demand current hL
  constructor
  · have hT : ∀ u v, ⟪(Matrix.toEuclideanLin L) u, v⟫ = ⟪u, (Matrix.toEuclideanLin L) v⟫ :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr hL.1
    have hS : ∀ u v, ⟪(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B₂)) u, v⟫
        = ⟪u, (Matrix.toEuclideanLin B₂ᵀ) v⟫ := by
      intro u v
      rw [LinearMap.coe_toContinuousLinearMap', ← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    have hb : HasFDerivAt (fun e => B₁ + (Matrix.toEuclideanLin B₂) e)
        (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B₂)) 0 := by
      have := (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B₂)).hasFDerivAt
        (x := (0 : OMA.S_arxiv_2405_00947.Vec n)) |>.const_add B₁
      simpa only [LinearMap.coe_toContinuousLinearMap'] using this
    have key := OMA.PGradient.quad_grad _ _ _ _ hT hS 0 hb
    simp only [map_zero, add_zero] at key
    exact key
  · have hT : ∀ u v, ⟪(Matrix.toEuclideanLin (Matrix.diagonal β)) u, v⟫
        = ⟪u, (Matrix.toEuclideanLin (Matrix.diagonal β)) v⟫ :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_diagonal β)
    have hS : ∀ u v, ⟪(ContinuousLinearMap.id ℝ (OMA.S_arxiv_2405_00947.Vec n)) u, v⟫
        = ⟪u, id v⟫ := fun u v => rfl
    have hb : HasFDerivAt (fun c => c - demand)
        (ContinuousLinearMap.id ℝ (OMA.S_arxiv_2405_00947.Vec n)) current :=
      (hasFDerivAt_id current).sub_const demand
    exact OMA.PGradient.quad_grad _ _ _ _ hT hS current hb
