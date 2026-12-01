import OMAStatements.S_arxiv_2609_32914
import Mathlib

namespace OMA.PIbp

theorem ibp (f g f' g' : ℝ → ℝ) (T : ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hf' : Continuous f') (hg' : Continuous g')
    (hb : f T * g T = f 0 * g 0) :
    (∫ x in (0 : ℝ)..T, f x * g' x) = -(∫ x in (0 : ℝ)..T, f' x * g x) := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => hf x) (fun x _ => hg x)
    (hf'.intervalIntegrable _ _) (hg'.intervalIntegrable _ _), hb]
  ring

theorem periodic_deriv {f : ℝ → ℝ} {T : ℝ} (hf : Function.Periodic f T) :
    Function.Periodic (deriv f) T := by
  intro x
  have h : (fun y => f (y + T)) = f := funext hf
  calc deriv f (x + T) = deriv (fun y => f (y + T)) x := (deriv_comp_add_const f T x).symm
    _ = deriv f x := by rw [h]

theorem periodic_iter {f : ℝ → ℝ} {T : ℝ} (hf : Function.Periodic f T) (k : ℕ) :
    Function.Periodic (iteratedDeriv k f) T := by
  induction k with
  | zero => rw [iteratedDeriv_zero]; exact hf
  | succ n ih => rw [iteratedDeriv_succ]; exact periodic_deriv ih

theorem hasDeriv_iter {u : ℝ → ℝ} (hu : ContDiff ℝ 4 u) (k : ℕ) (hk : k < 4) (x : ℝ) :
    HasDerivAt (iteratedDeriv k u) (iteratedDeriv (k + 1) u x) x := by
  rw [iteratedDeriv_succ]
  exact ((hu.differentiable_iteratedDeriv k (by exact_mod_cast hk)) x).hasDerivAt

theorem cont_iter {u : ℝ → ℝ} (hu : ContDiff ℝ 4 u) (k : ℕ) (hk : k ≤ 4) :
    Continuous (iteratedDeriv k u) :=
  hu.continuous_iteratedDeriv k (by exact_mod_cast hk)

theorem step {u : ℝ → ℝ} (hu : ContDiff ℝ 4 u) {T : ℝ} (hper : Function.Periodic u T)
    (j k : ℕ) (hj : j < 4) (hk : k < 4) :
    (∫ x in (0 : ℝ)..T, iteratedDeriv j u x * iteratedDeriv (k + 1) u x) =
      -(∫ x in (0 : ℝ)..T, iteratedDeriv (j + 1) u x * iteratedDeriv k u x) := by
  refine ibp (iteratedDeriv j u) (iteratedDeriv k u) (iteratedDeriv (j + 1) u)
    (iteratedDeriv (k + 1) u) T (hasDeriv_iter hu j hj) (hasDeriv_iter hu k hk)
    (cont_iter hu _ (by omega)) (cont_iter hu _ (by omega)) ?_
  have h1 := periodic_iter hper j 0
  have h2 := periodic_iter hper k 0
  rw [zero_add] at h1 h2
  rw [h1, h2]

end OMA.PIbp

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_32914.main := by
  intro u hu hper
  have s1 := OMA.PIbp.step hu hper 0 1 (by norm_num) (by norm_num)
  have s2 := OMA.PIbp.step hu hper 0 3 (by norm_num) (by norm_num)
  have s3 := OMA.PIbp.step hu hper 1 2 (by norm_num) (by norm_num)
  simp only [zero_add, Nat.reduceAdd, iteratedDeriv_zero, iteratedDeriv_one] at s1 s2 s3
  constructor
  · rw [s1]
    simp only [pow_two]
  · rw [s2, s3, neg_neg]
    simp only [pow_two]
