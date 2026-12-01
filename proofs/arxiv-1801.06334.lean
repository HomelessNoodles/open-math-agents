import OMAStatements.S_arxiv_1801_06334
import Mathlib

namespace OMA.PPreLie

theorem leib {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (p : V →ₗ[K] V →ₗ[K] V)
    (preLie : ∀ x y z, p x (p y z) - p (p x y) z = p y (p x z) - p (p y x) z)
    (x y z : V) :
    p x (p y z - p z y) - p (p y z - p z y) x =
      (p (p x y - p y x) z - p z (p x y - p y x)) + (p y (p x z - p z x) - p (p x z - p z x) y) := by
  have h1 := sub_eq_zero.mpr (preLie x y z)
  have h2 := sub_eq_zero.mpr (preLie z x y)
  have h3 := sub_eq_zero.mpr (preLie y z x)
  rw [← sub_eq_zero]
  have key : p x (p y z - p z y) - p (p y z - p z y) x -
      ((p (p x y - p y x) z - p z (p x y - p y x)) + (p y (p x z - p z x) - p (p x z - p z x) y)) =
      (p x (p y z) - p (p x y) z - (p y (p x z) - p (p y x) z)) +
      (p z (p x y) - p (p z x) y - (p x (p z y) - p (p x z) y)) +
      (p y (p z x) - p (p y z) x - (p z (p y x) - p (p z y) x)) := by
    simp only [map_sub, LinearMap.sub_apply]
    abel
  rw [key, h1, h2, h3]
  simp

end OMA.PPreLie

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_06334.main := by
  intro K V _ _ _ p preLie
  let L : LieRing V :=
    { (inferInstance : AddCommGroup V) with
      bracket := fun x y => p x y - p y x
      add_lie := by
        intro x y z
        show p (x + y) z - p z (x + y) = (p x z - p z x) + (p y z - p z y)
        simp only [map_add, LinearMap.add_apply]
        abel
      lie_add := by
        intro x y z
        show p x (y + z) - p (y + z) x = (p x y - p y x) + (p x z - p z x)
        simp only [map_add, LinearMap.add_apply]
        abel
      lie_self := by
        intro x
        show p x x - p x x = 0
        exact sub_self _
      leibniz_lie := by
        intro x y z
        exact OMA.PPreLie.leib p preLie x y z }
  let M : @LieAlgebra K V _ L :=
    @LieAlgebra.mk K V _ L (inferInstance : Module K V) (by
      intro a x y
      show p x (a • y) - p (a • y) x = a • (p x y - p y x)
      simp only [map_smul, LinearMap.smul_apply, smul_sub])
  exact ⟨L, M, rfl, fun x y => rfl, fun a x => rfl⟩
