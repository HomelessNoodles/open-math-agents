import OMAStatements.S_arxiv_2610_15234
import Mathlib

namespace OMA.PPadChoose

theorem not_dvd_of_norm_le_one (p : ℕ) [Fact p.Prime] (q : ℚ)
    (h : ‖(q : ℚ_[p])‖ ≤ 1) : ¬ p ∣ q.den :=
  Rat.padicValuation_le_one_iff.1 ((Padic.norm_rat_le_one_iff_padicValuation_le_one p).1 h)

theorem norm_choose_le_one (p : ℕ) [Fact p.Prime] (a : ℚ) (n : ℕ)
    (ha : ¬ p ∣ a.den) : ‖((Ring.choose a n : ℚ) : ℚ_[p])‖ ≤ 1 := by
  let x : ℤ_[p] := ⟨(a : ℚ_[p]), Padic.norm_rat_le_one ha⟩
  have h1 : ((Ring.choose a n : ℚ) : ℚ_[p]) = Ring.choose (a : ℚ_[p]) n := by
    have := Ring.map_choose (Rat.castHom ℚ_[p]) a n
    simpa using this
  have h2 : ((Ring.choose x n : ℤ_[p]) : ℚ_[p]) = Ring.choose (a : ℚ_[p]) n := by
    have := Ring.map_choose (PadicInt.Coe.ringHom (p := p)) x n
    exact this
  rw [h1, ← h2]
  exact PadicInt.norm_le_one _

end OMA.PPadChoose

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_15234.main := by
  intro p _ a n ha
  exact OMA.PPadChoose.not_dvd_of_norm_le_one p _ (OMA.PPadChoose.norm_choose_le_one p a n ha)
