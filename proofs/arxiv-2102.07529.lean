import OMAStatements.S_arxiv_2102_07529
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_07529.main := by
  intro a b m₁ m₂ m₃ m₄ bottom left right top h₁ h₂ h₃ h₄
  cases a <;> cases b <;> cases m₁ <;> cases m₂ <;> cases m₃ <;> cases m₄ <;>
    simp only [OMA.S_arxiv_2102_07529.surgery, OMA.S_arxiv_2102_07529.signAdjustment,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, if_true, if_false,
      Bool.false_eq_true] at h₁ h₂ h₃ h₄ ⊢ <;>
    first
    | decide
    | (exfalso; omega)
