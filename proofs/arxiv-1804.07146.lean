import OMAStatements.S_arxiv_1804_07146
import Mathlib

namespace OMA.PWords

open scoped BigOperators

/-- In a commutative monoid the product of a word depends only on the multiset of its
letters, so the number of word products is at most the number of multisets of size `ℓ`. -/
theorem card_image_words_le {G : Type*} [CommMonoid G] [DecidableEq G] {α : Type*} [Fintype α]
    [DecidableEq α] (h : α → G) (ℓ : ℕ) :
    ((Finset.univ : Finset (Fin ℓ → α)).image fun w => ∏ i, h (w i)).card
      ≤ (Fintype.card α + ℓ - 1).choose ℓ := by
  have hsub : ((Finset.univ : Finset (Fin ℓ → α)).image fun w => ∏ i, h (w i))
      ⊆ (Finset.univ : Finset (Sym α ℓ)).image (fun s => (s.1.map h).prod) := by
    intro x hx
    rw [Finset.mem_image] at hx ⊢
    obtain ⟨w, -, rfl⟩ := hx
    refine ⟨⟨Finset.univ.val.map w, by simp⟩, Finset.mem_univ _, ?_⟩
    show ((Finset.univ.val.map w).map h).prod = ∏ i, h (w i)
    rw [Multiset.map_map]
    rfl
  calc ((Finset.univ : Finset (Fin ℓ → α)).image fun w => ∏ i, h (w i)).card
      ≤ ((Finset.univ : Finset (Sym α ℓ)).image (fun s => (s.1.map h).prod)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Sym α ℓ)).card := Finset.card_image_le
    _ = Fintype.card (Sym α ℓ) := Finset.card_univ
    _ = (Fintype.card α + ℓ - 1).choose ℓ := Sym.card_sym_eq_choose ℓ

end OMA.PWords

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_07146.main := by
  intro G _ k ℓ g
  classical
  have h := OMA.PWords.card_image_words_le (Sum.elim g (fun j => (g j)⁻¹)) ℓ
  rw [Fintype.card_sum, Fintype.card_fin] at h
  have e : 2 * k + ℓ - 1 = k + k + ℓ - 1 := by omega
  rw [e]
  unfold OMA.S_arxiv_1804_07146.wordProducts
  convert h
