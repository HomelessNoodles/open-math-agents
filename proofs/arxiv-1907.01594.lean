import OMAStatements.S_arxiv_1907_01594
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_01594.main := by
  intro t row ht hrow
  constructor
  · funext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        OMA.S_arxiv_1907_01594.basisOperator, OMA.S_arxiv_1907_01594.e0,
        OMA.S_arxiv_1907_01594.e1, OMA.S_arxiv_1907_01594.e2, OMA.S_arxiv_1907_01594.e3,
        Matrix.kroneckerMap_apply] <;> ring_nf <;> simp [ht]
  · funext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        OMA.S_arxiv_1907_01594.basisOperator, OMA.S_arxiv_1907_01594.e0,
        OMA.S_arxiv_1907_01594.e1, OMA.S_arxiv_1907_01594.e2, OMA.S_arxiv_1907_01594.e3,
        Matrix.kroneckerMap_apply] <;> ring_nf <;> simp [hrow]
