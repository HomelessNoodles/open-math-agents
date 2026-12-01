import OMAStatements.S_arxiv_2104_00168
import Mathlib

namespace OMA.PCentralizer
open OMA.S_arxiv_2104_00168

theorem mem_cent (A X : Mat₂) : X ∈ centralizer A ↔ A * X = X * A := by
  simp only [centralizer, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, sub_eq_zero]

def diagMap : (Fin 2 → ℂ) →ₗ[ℂ] Mat₂ where
  toFun v := !![v 0, 0; 0, v 1]
  map_add' v w := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' c v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp

def jordMap : (Fin 2 → ℂ) →ₗ[ℂ] Mat₂ where
  toFun v := !![v 0, v 1; 0, v 0]
  map_add' v w := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' c v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp

theorem diagMap_apply (v : Fin 2 → ℂ) : diagMap v = !![v 0, 0; 0, v 1] := rfl

theorem jordMap_apply (v : Fin 2 → ℂ) : jordMap v = !![v 0, v 1; 0, v 0] := rfl

theorem diagMap_inj : Function.Injective diagMap := by
  intro v w h
  rw [diagMap_apply, diagMap_apply] at h
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 1) 1
  simp at h0 h1
  funext i
  fin_cases i
  · exact h0
  · exact h1

theorem jordMap_inj : Function.Injective jordMap := by
  intro v w h
  rw [jordMap_apply, jordMap_apply] at h
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 0) 1
  simp at h0 h1
  funext i
  fin_cases i
  · exact h0
  · exact h1

theorem cent_diag (a b : ℂ) (hab : a ≠ b) :
    centralizer !![a, 0; 0, b] = LinearMap.range diagMap := by
  ext X
  rw [mem_cent, LinearMap.mem_range]
  constructor
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
    simp at h01 h10
    have e01 : X 0 1 = 0 := by
      have h' : (a - b) * X 0 1 = 0 := by linear_combination h01
      exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hab)
    have e10 : X 1 0 = 0 := by
      have h' : (a - b) * X 1 0 = 0 := by linear_combination -h10
      exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hab)
    refine ⟨![X 0 0, X 1 1], ?_⟩
    rw [diagMap_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e01, e10]
  · rintro ⟨v, rfl⟩
    rw [diagMap_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

theorem cent_scalar (a : ℂ) : centralizer (a • (1 : Mat₂)) = ⊤ := by
  rw [eq_top_iff]
  intro X _
  rw [mem_cent, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

theorem cent_jord (a : ℂ) :
    centralizer !![a, 1; 0, a] = LinearMap.range jordMap := by
  ext X
  rw [mem_cent, LinearMap.mem_range]
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
    simp at h00 h01
    have e10 : X 1 0 = 0 := by linear_combination h00
    have e11 : X 1 1 = X 0 0 := by linear_combination h01
    refine ⟨![X 0 0, X 0 1], ?_⟩
    rw [jordMap_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e10, e11]
  · rintro ⟨v, rfl⟩
    rw [jordMap_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end OMA.PCentralizer

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_00168.main := by
  intro a b _ _ hab
  refine ⟨?_, ?_, ?_⟩
  · rw [OMA.PCentralizer.cent_diag a b hab,
      LinearMap.finrank_range_of_inj OMA.PCentralizer.diagMap_inj, Module.finrank_fin_fun]
  · rw [OMA.PCentralizer.cent_scalar a, finrank_top, Module.finrank_matrix]
    simp
  · rw [OMA.PCentralizer.cent_jord a,
      LinearMap.finrank_range_of_inj OMA.PCentralizer.jordMap_inj, Module.finrank_fin_fun]
