import OMAStatements.S_arxiv_2609_27799
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_27799.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y, z⟩
    refine ⟨y - z, z, 0, 0, x + z, ?_⟩
    simp only [OMA.S_arxiv_2609_27799.combination, OMA.S_arxiv_2609_27799.q₁,
      OMA.S_arxiv_2609_27799.q₂, OMA.S_arxiv_2609_27799.q₃, OMA.S_arxiv_2609_27799.q₄,
      OMA.S_arxiv_2609_27799.q₅, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  · decide
  · decide
  · intro a b c d e
    simp only [OMA.S_arxiv_2609_27799.combination, OMA.S_arxiv_2609_27799.q₁,
      OMA.S_arxiv_2609_27799.q₂, OMA.S_arxiv_2609_27799.q₃, OMA.S_arxiv_2609_27799.q₄,
      OMA.S_arxiv_2609_27799.q₅, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk_eq_zero,
      Prod.fst_zero, Prod.snd_zero]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨(c, c + d), ⟨by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
      rintro ⟨s, t⟩ ⟨_, _, hc, hd, _⟩
      simp only [Prod.mk.injEq]
      omega
    · rintro ⟨⟨s, t⟩, ⟨ha, hb, hc, hd, he⟩, _⟩
      subst ha hb hc hd he
      refine ⟨by ring, by ring, by ring⟩
