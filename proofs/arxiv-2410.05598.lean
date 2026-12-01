import OMAStatements.S_arxiv_2410_05598
import Mathlib

namespace OMA.PGroth

theorem completionMap_mk {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (M : A →+ B) (a : A) (a' : (⊤ : AddSubmonoid A)) :
    OMA.S_arxiv_2410_05598.completionMap M (AddLocalization.mk a a') =
      AddLocalization.mk (M a) ⟨M a', AddSubmonoid.mem_top _⟩ := by
  unfold OMA.S_arxiv_2410_05598.completionMap
  rw [AddLocalization.mk_eq_addMonoidOf_mk'_apply, AddSubmonoid.LocalizationMap.map_mk',
    AddLocalization.mk_eq_addMonoidOf_mk'_apply]

end OMA.PGroth

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_05598.main := by
  intro A B _ _ M unit hinj hstable x y hxy
  revert hxy
  refine AddLocalization.induction_on₂ x y ?_
  rintro ⟨a, a'⟩ ⟨b, b'⟩ h
  simp only [OMA.PGroth.completionMap_mk] at h
  rw [AddLocalization.mk_eq_mk_iff, AddLocalization.r_iff_exists] at h ⊢
  obtain ⟨⟨c, _⟩, hc⟩ := h
  simp only at hc ⊢
  have h1 : M (b' + a) + c = M (a' + b) + c := by
    rw [map_add, map_add, add_comm _ c, hc, add_comm]
  obtain ⟨n, hn⟩ := hstable _ _ ⟨c, h1⟩
  have h2 : b' + a + n • unit = a' + b + n • unit := by
    apply hinj
    simp only [map_add, map_nsmul] at hn ⊢
    exact hn
  refine ⟨⟨n • unit, AddSubmonoid.mem_top _⟩, ?_⟩
  simp only
  rw [add_comm _ (b' + a), h2, add_comm]
