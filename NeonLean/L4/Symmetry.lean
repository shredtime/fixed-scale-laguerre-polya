module

public import NeonLean.L4.Base

@[expose] public section

/-! Reflection for the extended quotients and their normalized local logarithms. -/
namespace NeonLean.L4.Cutoff
open Metric Filter
open scoped Topology ComplexConjugate

variable {f : ℂ → ℂ} (a : Cutoff f)

/-- Reflection for the quotient extends across every removed zero by the
identity principle. The finite factor is cancelled only near the origin. -/
theorem K_real (hf : IsRealEntire f) (n : ℕ) : IsRealEntire (a.K n) := by
  let q := Q (a.F n) a.m
  let G := conj ∘ a.K n ∘ conj
  have hd : Differentiable ℂ G :=
    fun _ => differentiableAt_conj_conj_iff.mpr (a.entire n _)
  have hc : Continuous q := by unfold q Q; fun_prop
  have hq0 : q 0 ≠ 0 := by simp [q, Q]
  have he : G = a.K n := by
    refine AnalyticOnNhd.eq_of_eventuallyEq
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr hd)
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr (a.entire n)) (z₀ := 0) ?_
    filter_upwards [hc.continuousAt.eventually_ne hq0] with z hz
    have hq : conj (q (conj z)) = q z := by
      simp [q, Q]
    have h := congrArg (conj : ℂ → ℂ) (a.fac n (conj z))
    change conj (f (conj z)) = conj (q (conj z) * a.K n (conj z)) at h
    rw [hf.conj_apply, show conj (conj z) = z by simp, map_mul, hq] at h
    exact mul_left_cancel₀ hz (h.symm.trans (a.fac n z))
  refine ⟨a.entire n, fun x => Complex.conj_eq_iff_im.mp ?_⟩
  simpa only [G, Function.comp_apply, Complex.conj_ofReal] using congrFun he (x : ℂ)

/-- The branch is fixed by its value at zero. Local injectivity of exp suffices,
since holomorphic uniqueness extends reflection throughout the disk. -/
theorem g_conj (hf : IsRealEntire f) (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (rad n)) :
    conj (a.g n (conj z)) = a.g n z := by
  let G := conj ∘ a.g n ∘ conj
  have hz0 : (0 : ℂ) ∈ ball (0 : ℂ) (rad n) := mem_ball_self (by unfold rad; positivity)
  have hm (w : ℂ) (hw : w ∈ ball (0 : ℂ) (rad n)) : conj w ∈ ball (0 : ℂ) (rad n) := by
    simpa only [mem_ball_zero_iff, Complex.norm_conj] using hw
  have ha := (a.holo n).analyticOnNhd isOpen_ball
  have hd : DifferentiableOn ℂ G (ball 0 (rad n)) := by
    intro w hw
    exact (differentiableAt_conj_conj_iff.mpr (ha _ (hm w hw)).differentiableAt).differentiableWithinAt
  have hG := hd.analyticOnNhd isOpen_ball
  have hsmall (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (h0 : g 0 = 0) :
      ∀ᶠ w in 𝓝 (0 : ℂ), (g w).im ∈ Set.Ioo (-Real.pi) Real.pi := by
    exact (Complex.continuous_im.continuousAt.comp hg.continuousAt).eventually
      (isOpen_Ioo.mem_nhds (by simp [h0, Real.pi_pos]))
  have he : G =ᶠ[𝓝 0] a.g n := by
    filter_upwards [hsmall G (hG _ hz0) (by simp [G, a.norm]),
      hsmall _ (ha _ hz0) (a.norm n), isOpen_ball.mem_nhds hz0] with w h₁ h₂ hw
    apply Complex.exp_inj_of_neg_pi_lt_of_le_pi h₁.1 h₁.2.le h₂.1 h₂.2.le
    change Complex.exp (conj (a.g n (conj w))) = _
    rw [Complex.exp_conj, a.exp n _ (hm w hw), a.exp n _ hw,
      (a.K_real hf n).conj_apply, show conj (conj w) = w by simp]
  exact hG.eqOn_of_preconnected_of_eventuallyEq ha
    (convex_ball (0 : ℂ) (rad n)).isPreconnected hz0 he hz

/-- No condition on f(x) is needed at an interior real point. -/
theorem g_real (hf : IsRealEntire f) (n : ℕ) (x : ℝ) (hx : |x| < rad n) :
    (a.g n (x : ℂ)).im = 0 := by
  have hm : (x : ℂ) ∈ ball (0 : ℂ) (rad n) := by simpa [mem_ball_zero_iff] using hx
  apply Complex.conj_eq_iff_im.mp
  simpa only [Complex.conj_ofReal] using a.g_conj hf n hm

end NeonLean.L4.Cutoff
