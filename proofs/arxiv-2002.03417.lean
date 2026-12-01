import OMAStatements.S_arxiv_2002_03417
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_03417.main := by
  intro g n hg hgn
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 2 := ⟨g - 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hkm : k ≤ m := by omega
  have e1 : m + 2 - 2 = m := by omega
  have e2 : k + 2 - 1 = k + 1 := by omega
  have e3 : k + 2 - 2 = k := by omega
  have e4 : m + 2 - 1 = m + 1 := by omega
  rw [e1, e2, e3, e4]
  have hpas : (m + 1).choose (k + 1) = m.choose k + m.choose (k + 1) :=
    Nat.choose_succ_succ m k
  have hmul : (m + 1) * m.choose k = (m + 1).choose (k + 1) * (k + 1) :=
    Nat.add_one_mul_choose_eq m k
  have hB : 0 < m.choose k := Nat.choose_pos hkm
  have hpasQ : ((m + 1).choose (k + 1) : ℚ) = (m.choose k : ℚ) + (m.choose (k + 1) : ℚ) := by
    exact_mod_cast hpas
  have hmulQ : ((m : ℚ) + 1) * (m.choose k : ℚ) =
      ((m + 1).choose (k + 1) : ℚ) * ((k : ℚ) + 1) := by
    exact_mod_cast hmul
  have hBQ : (0 : ℚ) < (m.choose k : ℚ) := by exact_mod_cast hB
  have hD : ((m + 1).choose (k + 1) : ℚ) ≠ 0 := by
    rw [hpasQ]; positivity
  have hn : ((m : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  have h1 : ((m : ℚ) + 2 - 1) = (m : ℚ) + 1 := by ring
  have h2 : ((k : ℚ) + 2 - 1) = (k : ℚ) + 1 := by ring
  rw [h1, h2]
  have hr : ((k : ℚ) + 1) / ((m : ℚ) + 1) =
      (m.choose k : ℚ) / ((m + 1).choose (k + 1) : ℚ) := by
    rw [div_eq_div_iff hn hD]
    linear_combination -hmulQ
  rw [hr, div_eq_iff hD, add_mul, div_mul_cancel₀ _ hD]
  linear_combination (-2 : ℚ) * hpasQ
