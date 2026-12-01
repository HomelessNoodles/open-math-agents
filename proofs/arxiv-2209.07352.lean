import OMAStatements.S_arxiv_2209_07352
import Mathlib

open scoped ContDiff Topology
open Set Filter

namespace OMA.PAntideriv

/-- Fundamental theorem of calculus within an order-connected set: the integral from a base
point `c ∈ I` of a function continuous on `I` has derivative `g z` within `I` at each `z ∈ I`. -/
theorem hasDerivWithinAt_integral {I : Set ℝ} (hI : I.OrdConnected) {g : ℝ → ℝ}
    (hg : ContinuousOn g I) {c : ℝ} (hc : c ∈ I) {z : ℝ} (hz : z ∈ I) :
    HasDerivWithinAt (fun x => ∫ t in c..x, g t) (g z) I z := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hcont := hg z hz
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨δ, hδ, hδ'⟩ := hcont ε hε
  have hmem : ∀ᶠ x in 𝓝[I] z, x ∈ I ∧ dist x z < δ := by
    have h1 : ∀ᶠ x in 𝓝[I] z, x ∈ I := self_mem_nhdsWithin
    have h2 : ∀ᶠ x in 𝓝[I] z, dist x z < δ :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds z hδ)
    exact h1.and h2
  filter_upwards [hmem] with x hx
  obtain ⟨hxI, hxd⟩ := hx
  have hint : ∀ a b, a ∈ I → b ∈ I → IntervalIntegrable g MeasureTheory.volume a b :=
    fun a b ha hb => (hg.mono (hI.uIcc_subset ha hb)).intervalIntegrable
  rw [intervalIntegral.integral_interval_sub_left (hint c x hc hxI) (hint c z hc hz)]
  have hsub : (∫ t in z..x, g t) - (x - z) • g z = ∫ t in z..x, (g t - g z) := by
    rw [intervalIntegral.integral_sub (hint z x hz hxI) intervalIntegrable_const,
      intervalIntegral.integral_const]
  rw [hsub]
  have hb : ∀ t ∈ Set.uIoc z x, ‖g t - g z‖ ≤ ε := by
    intro t ht
    have htI : t ∈ I := hI.uIcc_subset hz hxI (uIoc_subset_uIcc ht)
    have htd : dist t z < δ := by
      rw [Real.dist_eq] at hxd ⊢
      rw [abs_lt] at hxd ⊢
      rw [Set.mem_uIoc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · constructor <;> linarith
      · constructor <;> linarith
    have := hδ' htI htd
    rw [Real.dist_eq] at this
    rw [Real.norm_eq_abs]
    exact le_of_lt this
  calc ‖∫ t in z..x, (g t - g z)‖ ≤ ε * |x - z| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hb
    _ = ε * ‖x - z‖ := by rw [Real.norm_eq_abs]

/-- A smooth function on an order-connected subset of `ℝ` has a smooth antiderivative there. -/
theorem exists_antideriv {I : Set ℝ} (hI : I.OrdConnected) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g I) :
    ∃ F : ℝ → ℝ, ContDiffOn ℝ ∞ F I ∧ ∀ z ∈ I, HasDerivWithinAt F (g z) I z := by
  rcases I.eq_empty_or_nonempty with h | ⟨c, hc⟩
  · subst h
    exact ⟨fun _ => 0, contDiffOn_empty, fun z hz => by simp at hz⟩
  have hder : ∀ z ∈ I, HasDerivWithinAt (fun x => ∫ t in c..x, g t) (g z) I z :=
    fun z hz => hasDerivWithinAt_integral hI hg.continuousOn hc hz
  refine ⟨fun x => ∫ t in c..x, g t, ?_, hder⟩
  rw [contDiffOn_infty]
  intro n
  have h1 : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) (fun x => ∫ t in c..x, g t) I := by
    rw [contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
    intro x hx
    refine ⟨I, ?_, ?_, fun y => (1 : ℝ →L[ℝ] ℝ).smulRight (g y), ?_, ?_⟩
    · rw [insert_eq_of_mem hx]
      exact self_mem_nhdsWithin
    · intro h
      exact absurd h (by simp)
    · intro y hy
      exact (hder y hy).hasFDerivWithinAt
    · exact contDiffOn_const.smulRight (contDiffOn_infty.1 hg n)
  exact h1.of_le (by simp)

end OMA.PAntideriv

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_07352.main := by
  intro B I hI h0 V hV
  obtain ⟨F, hF, hFd⟩ := OMA.PAntideriv.exists_antideriv hI
    (g := fun x => V x * x ^ B) (hV.mul (contDiffOn_id.pow B))
  have hne : ∀ x ∈ I, x ^ (B + 1) ≠ 0 := fun x hx => pow_ne_zero _ (fun h => h0 (h ▸ hx))
  refine ⟨fun x => F x / x ^ (B + 1), ?_, ?_⟩
  · exact hF.div (contDiffOn_id.pow (B + 1)) hne
  · intro z hz
    refine (hFd z hz).congr_of_mem ?_ hz
    intro x hx
    exact div_mul_cancel₀ (F x) (hne x hx)
