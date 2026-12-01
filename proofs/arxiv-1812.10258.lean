import OMAStatements.S_arxiv_1812_10258
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_10258.main := by
  intro R _ a c c' hc f
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [f, OMA.S_arxiv_1812_10258.changeCoordinates]
  · intro x y
    simp only [f, OMA.S_arxiv_1812_10258.changeCoordinates, OMA.S_arxiv_1812_10258.multiply,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq]
    refine ⟨trivial, ?_⟩
    rw [hc]
    ring
  · intro x
    simp only [f, OMA.S_arxiv_1812_10258.changeCoordinates, OMA.S_arxiv_1812_10258.comultiply,
      OMA.S_arxiv_1812_10258.tensorChange, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    rw [hc]
    refine ⟨by ring, trivial, trivial, by ring⟩
  · intro x
    simp only [f, OMA.S_arxiv_1812_10258.changeCoordinates, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [← mul_assoc, Units.inv_mul, one_mul]
  · intro b x
    simp only [f, OMA.S_arxiv_1812_10258.changeCoordinates, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, Units.val_mul, mul_assoc]
