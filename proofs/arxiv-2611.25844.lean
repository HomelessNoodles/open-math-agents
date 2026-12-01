import OMAStatements.S_arxiv_2611_25844
import Mathlib

namespace OMA.PSinc2

theorem helper (R z : ℝ) (hR : 0 < R) :
    (∫ ξ in -R..R, Complex.exp ((z * ξ : ℝ) * Complex.I)) / (2 * (R : ℂ)) =
      (Real.sinc (z * R) : ℂ) := by
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  by_cases hz : z = 0
  · subst hz
    have hint : (∫ ξ in -R..R, Complex.exp (((0 : ℝ) * ξ : ℝ) * Complex.I)) = 2 * (R : ℂ) := by
      have hpt : ∀ ξ : ℝ, Complex.exp (((0 : ℝ) * ξ : ℝ) * Complex.I) = 1 := by
        intro ξ
        rw [zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
      simp only [hpt]
      rw [intervalIntegral.integral_const]
      simp only [Complex.real_smul]
      push_cast
      ring
    rw [hint, zero_mul, Real.sinc_zero, Complex.ofReal_one]
    exact div_self (mul_ne_zero h2 hRc)
  · have hzc : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
    have hc : (z : ℂ) * Complex.I ≠ 0 := mul_ne_zero hzc Complex.I_ne_zero
    have hzRc : (z : ℂ) * (R : ℂ) ≠ 0 := mul_ne_zero hzc hRc
    have hpt : ∀ ξ : ℝ, Complex.exp ((z * ξ : ℝ) * Complex.I) =
        Complex.exp ((z : ℂ) * Complex.I * (ξ : ℂ)) := by
      intro ξ
      congr 1
      push_cast
      ring
    have hint : (∫ ξ in -R..R, Complex.exp ((z * ξ : ℝ) * Complex.I)) =
        ∫ ξ in -R..R, Complex.exp ((z : ℂ) * Complex.I * (ξ : ℂ)) :=
      intervalIntegral.integral_congr (fun ξ _ => hpt ξ)
    rw [hint, integral_exp_mul_complex hc]
    have hzR : z * R ≠ 0 := mul_ne_zero hz hR.ne'
    rw [Real.sinc_of_ne_zero hzR]
    have hcast : ((Real.sin (z * R) / (z * R) : ℝ) : ℂ) =
        Complex.sin ((z : ℂ) * (R : ℂ)) / ((z : ℂ) * (R : ℂ)) := by
      push_cast
      rfl
    have hs : Complex.sin ((z : ℂ) * (R : ℂ)) =
        (Complex.exp (-((z : ℂ) * (R : ℂ)) * Complex.I) -
          Complex.exp ((z : ℂ) * (R : ℂ) * Complex.I)) * Complex.I / 2 := by
      rw [← Complex.two_sin ((z : ℂ) * (R : ℂ))]
      ring
    have e1 : (z : ℂ) * Complex.I * (R : ℂ) = (z : ℂ) * (R : ℂ) * Complex.I := by
      ring
    have e2 : (z : ℂ) * Complex.I * ((-R : ℝ) : ℂ) = -((z : ℂ) * (R : ℂ)) * Complex.I := by
      push_cast
      ring
    rw [hcast, hs, e1, e2]
    generalize Complex.exp (-((z : ℂ) * (R : ℂ)) * Complex.I) = A
    generalize Complex.exp ((z : ℂ) * (R : ℂ) * Complex.I) = B
    rw [div_div, div_div, div_eq_div_iff (mul_ne_zero hc (mul_ne_zero h2 hRc))
      (mul_ne_zero h2 hzRc)]
    linear_combination (-(A - B) * 2 * (z : ℂ) * (R : ℂ)) * Complex.I_mul_I

end OMA.PSinc2

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25844.main := by
  intro x z hx
  have h1 : 0 < 1 - x ^ 2 := by
    have ha := hx.1
    have hb := hx.2
    nlinarith
  have hs : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1
  have hR : 0 < OMA.S_arxiv_2611_25844.radius x := by
    unfold OMA.S_arxiv_2611_25844.radius
    exact one_div_pos.mpr hs
  have hzR : z / Real.sqrt (1 - x ^ 2) = z * OMA.S_arxiv_2611_25844.radius x := by
    unfold OMA.S_arxiv_2611_25844.radius
    rw [div_eq_mul_one_div]
  rw [hzR]
  exact OMA.PSinc2.helper (OMA.S_arxiv_2611_25844.radius x) z hR
