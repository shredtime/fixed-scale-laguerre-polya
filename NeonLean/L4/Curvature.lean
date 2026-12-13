module

public import NeonLean.L4.Base

@[expose] public section

/-! The logarithmic derivatives of a common finite cutoff. All differentiations
of reciprocal factors are made at points where the original function is nonzero. -/
namespace NeonLean.L4.Cutoff
open Filter Metric Topology
open scoped ComplexConjugate
noncomputable section

variable {f : ℂ → ℂ} (a : Cutoff f)

private theorem refl_deriv (hf : IsRealEntire f) :
    conj ∘ deriv f ∘ conj = deriv f := by
  have he : conj ∘ f ∘ conj = f := by
    funext z
    simp [hf.conj_apply]
  rw [← deriv_conj_conj, he]

private theorem refl_logDeriv (hf : IsRealEntire f) (x : ℝ) :
    (deriv (logDeriv f) (x : ℂ)).im = 0 := by
  have he : conj ∘ logDeriv f ∘ conj = logDeriv f := by
    funext z
    have hd : conj (deriv f (conj z)) = deriv f z := congrFun (refl_deriv hf) z
    simp only [Function.comp_apply, logDeriv_apply, map_div₀, hd, hf.conj_apply]
    simp only [starRingEnd_apply, star_star]
  have hd : conj ∘ deriv (logDeriv f) ∘ conj = deriv (logDeriv f) := by
    rw [← deriv_conj_conj, he]
  apply Complex.conj_eq_iff_im.mp
  simpa only [Function.comp_apply, Complex.conj_ofReal] using congrFun hd (x : ℂ)

private theorem factor_logDeriv {z t : ℂ} (ht : t ≠ 0) (hz : t - z ≠ 0) (m : ℕ) :
    logDeriv (fun w : ℂ => (1 - w / t) ^ m) z = -((m : ℂ) / (t - z)) := by
  have hd := ((hasDerivAt_id' z).div_const t).const_sub 1
  rw [logDeriv_fun_pow hd.differentiableAt, logDeriv_apply, hd.deriv]
  rw [show 1 - z / t = (t - z) / t by rw [sub_div, div_self ht]]
  field_simp

private theorem avoid_root (n : ℕ) {z : ℂ} (hz : f z ≠ 0) {t : ℝ} (ht : t ∈ a.F n) :
    (t : ℂ) - z ≠ 0 := by
  intro h
  exact hz ((sub_eq_zero.mp h) ▸ ((a.mem n t).mp ht).1)

private theorem product_logDeriv (n : ℕ) {z : ℂ} (hz : f z ≠ 0) :
    logDeriv (Q (a.F n) a.m) z = -∑ t ∈ a.F n, (a.m t : ℂ) / (t - z) := by
  have hn : Q (a.F n) a.m z ≠ 0 := left_ne_zero_of_mul (by rwa [← a.fac n z])
  have h0 : f 0 = 1 := by
    have hrad : 0 < rad n := by unfold rad; positivity
    rw [a.fac n 0, ← a.exp n 0 (mem_ball_self hrad)]
    simp [Q, a.norm]
  let u := fun t : ℝ => fun w : ℂ => (1 - w / (t : ℂ)) ^ a.m t
  have hne : ∀ t ∈ a.F n, u t z ≠ 0 := Finset.prod_ne_zero_iff.mp hn
  have hd : ∀ t ∈ a.F n, DifferentiableAt ℂ (u t) z := by
    intro t _
    unfold u
    fun_prop
  rw [show Q (a.F n) a.m = fun w => ∏ t ∈ a.F n, u t w from rfl,
    logDeriv_fun_prod hne hd, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have ht0 : (t : ℂ) ≠ 0 := by
    intro h
    have h1 := ((a.mem n t).mp ht).1
    simp [h, h0] at h1
  exact factor_logDeriv ht0 (a.avoid_root n hz ht) (a.m t)

/-- The derivative of the analytic logarithm includes the finite first-order
counterterms from all signed zeros, with multiplicity. -/
theorem deriv_g (n : ℕ) {z : ℂ} (hz : f z ≠ 0) (hr : z ∈ ball (0 : ℂ) (rad n)) :
    deriv (a.g n) z = logDeriv f z + ∑ t ∈ a.F n, (a.m t : ℂ) / (t - z) := by
  have hd : DifferentiableAt ℂ (a.g n) z := (a.holo n).differentiableAt (isOpen_ball.mem_nhds hr)
  have hq : DifferentiableAt ℂ (Q (a.F n) a.m) z := by unfold Q; fun_prop
  have hn : Q (a.F n) a.m z * a.K n z ≠ 0 := by rwa [← a.fac]
  have he : a.K n =ᶠ[𝓝 z] fun w => Complex.exp (a.g n w) := by
    filter_upwards [isOpen_ball.mem_nhds hr] with w hw using (a.exp n w hw).symm
  have hk : logDeriv (a.K n) z = deriv (a.g n) z := by
    rw [(logDeriv_congr_nhds he).eq_of_nhds,
      logDeriv_fun_comp (Complex.differentiable_exp _) hd, Complex.logDeriv_exp,
      Pi.one_apply, one_mul]
  have hp : logDeriv f z = logDeriv (Q (a.F n) a.m) z + logDeriv (a.K n) z := by
    have heq : f = fun w => Q (a.F n) a.m w * a.K n w := funext (a.fac n)
    refine (congrArg (fun F => logDeriv F z) heq).trans ?_
    exact logDeriv_fun_mul z (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn) hq (a.entire n z)
  rw [hp, hk, a.product_logDeriv n hz]
  ring

private theorem second_eq (hf : IsRealEntire f) (n : ℕ) (x : ℝ)
    (hx : f x ≠ 0) (hr : |x| < rad n) :
    deriv (deriv (a.g n)) (x : ℂ) =
      deriv (logDeriv f) (x : ℂ) + (a.invSum n x : ℂ) := by
  have hm : (x : ℂ) ∈ ball (0 : ℂ) (rad n) := by
    simpa [mem_ball_zero_iff] using hr
  have hnear : deriv (a.g n) =ᶠ[𝓝 (x : ℂ)] fun z =>
      logDeriv f z + ∑ t ∈ a.F n, (a.m t : ℂ) / (t - z) := by
    filter_upwards [isOpen_ball.mem_nhds hm, hf.1.continuous.continuousAt.eventually_ne hx]
      with z hz hn using a.deriv_g n hn hz
  have hd : DifferentiableAt ℂ (logDeriv f) (x : ℂ) :=
    (hf.1.deriv _).fun_div (hf.1 _) hx
  have hs : HasDerivAt (fun z : ℂ => ∑ t ∈ a.F n, (a.m t : ℂ) / (t - z))
      (a.invSum n x : ℂ) (x : ℂ) := by
    unfold invSum
    push_cast
    apply HasDerivAt.fun_sum
    intro t ht
    simpa only [zero_mul, mul_neg, mul_one, zero_sub, neg_neg] using
      (hasDerivAt_const (x : ℂ) (a.m t : ℂ)).fun_div
        ((hasDerivAt_id' (x : ℂ)).const_sub (t : ℂ)) (a.avoid_root n hx ht)
  exact ((hd.hasDerivAt.add hs).congr_of_eventuallyEq hnear).deriv

/-- Removing the zeros adds a positive inverse-square sum to real curvature. -/
theorem curvature (hf : IsRealEntire f) (n : ℕ) (x : ℝ) (hx : f x ≠ 0) (hr : |x| < rad n) :
    a.D n x = (deriv (logDeriv f) (x : ℂ)).re + a.invSum n x := by
  rw [D, a.second_eq hf n x hx hr, Complex.add_re, Complex.ofReal_re]

/-- The second derivative is real at every eligible center inside the cutoff. -/
theorem real_second (hf : IsRealEntire f) (n : ℕ) (x : ℝ) (hx : f x ≠ 0) (hr : |x| < rad n) :
    (deriv (deriv (a.g n)) (x : ℂ)).im = 0 := by
  rw [a.second_eq hf n x hx hr, Complex.add_im, refl_logDeriv hf, Complex.ofReal_im, add_zero]

/-- The linear counterterm is kept with the same signed zeros as the product. -/
theorem slope (hf : IsRealEntire f) (h0 : f 0 = 1) (n : ℕ) :
    deriv (a.g n) 0 = (↑((deriv f 0).re + ∑ t ∈ a.F n, (a.m t : ℝ) / t) : ℂ) := by
  have hrad : 0 < rad n := by unfold rad; positivity
  have hd : conj (deriv f 0) = deriv f 0 := by
    simpa only [Function.comp_apply, map_zero] using congrFun (refl_deriv hf) 0
  rw [a.deriv_g n (by simp [h0]) (mem_ball_self hrad), logDeriv_apply, h0, div_one]
  push_cast
  simp only [sub_zero, Complex.conj_eq_iff_re.mp hd]

end
end NeonLean.L4.Cutoff
