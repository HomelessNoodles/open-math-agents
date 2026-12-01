import OMAStatements.S_arxiv_2504_04489
import Mathlib

namespace OMA.PMajor

open OMA.S_arxiv_2504_04489

theorem lower (a : ℕ → ℤ) (N : ℕ) (q : ℤ) (k : ℕ) (hk : k ≤ N) :
    (k : ℤ) * q + partialSum a k ≤ shiftedPositive a N q := by
  unfold partialSum shiftedPositive
  have h1 : (k : ℤ) * q + ∑ i ∈ Finset.range k, a i = ∑ i ∈ Finset.range k, (q + a i) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [h1]
  calc ∑ i ∈ Finset.range k, (q + a i) ≤ ∑ i ∈ Finset.range k, max 0 (q + a i) :=
        Finset.sum_le_sum (fun i _ => le_max_right _ _)
    _ ≤ ∑ i ∈ Finset.range N, max 0 (q + a i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hk)
          (fun i _ _ => le_max_left _ _)

theorem upper (a : ℕ → ℤ) (N : ℕ) (q : ℤ) (k : ℕ) (hk : k ≤ N)
    (hlo : ∀ i, i < k → 0 ≤ q + a i) (hhi : ∀ i, k ≤ i → i < N → q + a i ≤ 0) :
    shiftedPositive a N q ≤ (k : ℤ) * q + partialSum a k := by
  unfold partialSum shiftedPositive
  have h1 : (k : ℤ) * q + ∑ i ∈ Finset.range k, a i = ∑ i ∈ Finset.range k, (q + a i) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [h1, ← Finset.sum_range_add_sum_Ico _ hk]
  have h2 : ∑ i ∈ Finset.range k, max 0 (q + a i) = ∑ i ∈ Finset.range k, (q + a i) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact max_eq_right (hlo i (Finset.mem_range.mp hi))
  have h3 : ∑ i ∈ Finset.Ico k N, max 0 (q + a i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_Ico] at hi
    exact max_eq_left (hhi i hi.1 hi.2)
  rw [h2, h3, add_zero]

theorem exists_upper (a : ℕ → ℤ) (N : ℕ) (ha : decreasingOn a N) (q : ℤ) :
    ∃ k, k ≤ N ∧ shiftedPositive a N q ≤ (k : ℤ) * q + partialSum a k := by
  classical
  have hex : ∃ k, k = N ∨ q + a k ≤ 0 := ⟨N, Or.inl rfl⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (Or.inl rfl), ?_⟩
  apply upper a N q _ (Nat.find_min' hex (Or.inl rfl))
  · intro i hi
    have := Nat.find_min hex hi
    simp only [not_or, not_le] at this
    exact le_of_lt this.2
  · intro i hki hiN
    rcases Nat.find_spec hex with h | h
    · omega
    · have := ha (Nat.find hex) i hki hiN
      linarith

end OMA.PMajor

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_04489.main := by
  intro n μ ν hμ hν _
  constructor
  · intro h q
    obtain ⟨k, hk, hle⟩ := OMA.PMajor.exists_upper μ (n+1) hμ q
    have h2 := OMA.PMajor.lower ν (n+1) q k hk
    have h3 := h k hk
    linarith
  · intro h k hk
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [OMA.S_arxiv_2504_04489.partialSum]
    · have h1 := OMA.PMajor.lower μ (n+1) (-ν (k-1)) k hk
      have h2 := OMA.PMajor.upper ν (n+1) (-ν (k-1)) k hk
        (fun i hi => by have := hν i (k-1) (by omega) (by omega); linarith)
        (fun i hki hiN => by have := hν (k-1) i (by omega) hiN; linarith)
      have h3 := h (-ν (k-1))
      linarith
