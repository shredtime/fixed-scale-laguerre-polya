module

public import NeonLean.L4.Base

@[expose] public section

/-! Recovery via the logarithmic derivative. The real centers are only used
inside a common nonvanishing neighborhood of zero. Neither the linear
coefficients in the exponential nor the cutoff polynomials need separate
compactness bounds. -/
namespace NeonLean.L4.Cutoff

open Metric Filter
open scoped Topology
noncomputable section

variable {f : ℂ → ℂ} (a : Cutoff f) {F : ℕ → ℂ → ℂ}

private theorem entire_limit
    (hF : ∀ n : ℕ, Differentiable ℂ (F n))
    (hb : ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ n, ∀ z : ℂ, ‖z‖ ≤ R → ‖F n z‖ ≤ C) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ TendstoLocallyUniformlyOn F G L3.tail Set.univ := by
  have hx (z : ℂ) : ∃ w : ℂ, Tendsto (fun n => F n z) L3.tail (𝓝 w) := by
    obtain ⟨C, hC⟩ := hb (‖z‖ + 1) (by positivity)
    let u := Ultrafilter.map (fun n => F n z) (Ultrafilter.of (atTop : Filter ℕ))
    have hm : closedBall (0 : ℂ) C ∈ u := by
      change ∀ᶠ n in L3.tail, F n z ∈ closedBall (0 : ℂ) C
      exact Eventually.of_forall fun n => mem_closedBall_zero_iff.mpr
        (hC n z (le_add_of_nonneg_right zero_le_one))
    obtain ⟨x, _, ht⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' u hm
    exact ⟨x, ht⟩
  choose G hG using hx
  have hd : ∀ i, DifferentiableOn ℂ (F i) Set.univ := fun i => (hF i).differentiableOn
  have ht : TendstoLocallyUniformlyOn F G L3.tail Set.univ := by
    refine L3.locallyUniform_of_pointwise isOpen_univ hd ?_ (fun z _ => hG z)
    intro z _
    obtain ⟨C, hC⟩ := hb (‖z‖ + 1) (by positivity)
    refine ⟨1, C, zero_lt_one, fun n w hw => hC n w ?_⟩
    linarith only [norm_sub_norm_le w z, mem_ball_iff_norm.mp hw]
  exact ⟨G, differentiableOn_univ.mp
    (ht.differentiableOn (Eventually.of_forall hd) isOpen_univ), ht⟩

private theorem local_factor
    (he : ∀ n z, F n z = Q (a.F n) a.m z * Complex.exp
      (deriv (a.g n) 0 * z + deriv (deriv (a.g n)) 0 / 2 * z ^ 2))
    (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (rad n)) :
    F n z = f z * Complex.exp
      (deriv (a.g n) 0 * z + deriv (deriv (a.g n)) 0 / 2 * z ^ 2 - a.g n z) := by
  rw [he, a.fac n z, ← a.exp n z hz, mul_assoc, ← Complex.exp_add, add_sub_cancel]

private theorem local_slope
    (hf : Differentiable ℂ f)
    (he : ∀ n z, F n z = Q (a.F n) a.m z * Complex.exp
      (deriv (a.g n) 0 * z + deriv (deriv (a.g n)) 0 / 2 * z ^ 2))
    (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (rad n)) (hn : f z ≠ 0) :
    logDeriv (F n) z = logDeriv f z +
      (deriv (a.g n) 0 + deriv (deriv (a.g n)) 0 * z - deriv (a.g n) z) := by
  let p := fun w : ℂ =>
    deriv (a.g n) 0 * w + deriv (deriv (a.g n)) 0 / 2 * w ^ 2 - a.g n w
  have hp : HasDerivAt p (deriv (a.g n) 0 + deriv (deriv (a.g n)) 0 * z - deriv (a.g n) z) z := by
    have dg := (a.holo n).differentiableAt (isOpen_ball.mem_nhds hz)
    have hi := hasDerivAt_id' z
    convert ((hi.const_mul (deriv (a.g n) 0)).add
      ((hi.pow 2).const_mul (deriv (deriv (a.g n)) 0 / 2))).sub dg.hasDerivAt using 1
    ring
  have hq : F n =ᶠ[𝓝 z] f * (Complex.exp ∘ p) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact a.local_factor he n hw
  rw [(logDeriv_congr_nhds hq).eq_of_nhds,
    logDeriv_mul (g := Complex.exp ∘ p) z hn (Complex.exp_ne_zero (p z)) (hf z)
      hp.cexp.differentiableAt,
    logDeriv_comp (Complex.differentiable_exp (p z)) hp.differentiableAt,
    Complex.logDeriv_exp, Pi.one_apply, one_mul, hp.deriv]

private theorem local_curvature
    (hf : Differentiable ℂ f)
    (he : ∀ n z, F n z = Q (a.F n) a.m z * Complex.exp
      (deriv (a.g n) 0 * z + deriv (deriv (a.g n)) 0 / 2 * z ^ 2))
    (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (rad n)) (hn : f z ≠ 0) :
    deriv (logDeriv (F n)) z = deriv (logDeriv f) z +
      (deriv (deriv (a.g n)) 0 - deriv (deriv (a.g n)) z) := by
  have hq : logDeriv (F n) =ᶠ[𝓝 z] fun w => logDeriv f w +
      (deriv (a.g n) 0 + deriv (deriv (a.g n)) 0 * w - deriv (a.g n) w) := by
    filter_upwards [isOpen_ball.mem_nhds hz, (hf z).continuousAt.eventually_ne hn] with w hw hnw
    exact a.local_slope hf he n hw hnw
  have df : DifferentiableAt ℂ (logDeriv f) z := (hf.deriv z).div (hf z) hn
  have dg := ((a.holo n).deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)
  rw [hq.deriv_eq]
  simpa only [mul_one] using! (df.hasDerivAt.add
    ((((hasDerivAt_id' z).const_mul (deriv (deriv (a.g n)) 0)).const_add
      (deriv (a.g n) 0)).sub dg.hasDerivAt)).deriv

private theorem identify {G : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : Differentiable ℂ f) (hG : Differentiable ℂ G)
    (hf0 : f 0 = 1) (hG0 : G 0 = 1)
    (hfn : ∀ z ∈ ball (0 : ℂ) r, f z ≠ 0) (hGn : ∀ z ∈ ball (0 : ℂ) r, G z ≠ 0)
    (hs : logDeriv G 0 = logDeriv f 0)
    (hc : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) r →
      deriv (logDeriv G) (x : ℂ) = deriv (logDeriv f) (x : ℂ)) : G = f := by
  have dG : DifferentiableOn ℂ (logDeriv G) (ball 0 r) :=
    hG.deriv.differentiableOn.div hG.differentiableOn hGn
  have df : DifferentiableOn ℂ (logDeriv f) (ball 0 r) :=
    hf.deriv.differentiableOn.div hf.differentiableOn hfn
  have hp := (convex_ball (0 : ℂ) r).isPreconnected
  have hz : (0 : ℂ) ∈ ball 0 r := mem_ball_self hr
  have hcur : Set.EqOn (deriv (logDeriv G)) (deriv (logDeriv f)) (ball 0 r) := by
    refine (dG.analyticOnNhd isOpen_ball).deriv.eqOn_of_preconnected_of_mem_closure
      (df.analyticOnNhd isOpen_ball).deriv hp hz ?_
    have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
      simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin, ht (ball_mem_nhds _ hr)] with x hx hx'
    exact ⟨hc x hx', Complex.ofReal_ne_zero.mpr hx⟩
  have he := isOpen_ball.eqOn_of_deriv_eq hp dG df hcur hz hs
  obtain ⟨c, _, heq⟩ := (logDeriv_eqOn_iff hG.differentiableOn hf.differentiableOn
    isOpen_ball hp hfn hGn).mp he
  have h1 : c = 1 := by simpa [hG0, hf0] using (heq hz).symm
  rw [h1, one_smul] at heq
  apply (Complex.analyticOnNhd_univ_iff_differentiable.mpr hG).eq_of_eventuallyEq
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hf) (z₀ := 0)
  filter_upwards [ball_mem_nhds (0 : ℂ) hr] with w hw using heq hw

/-- The approximants converge to the original entire function along a common
ultrafilter refining the tail filter. The common curvature limit is used only
at nonzero values of the original function. -/
theorem recover (hf : IsRealEntire f) (h0 : f 0 = 1)
    (hlim : ∃ c : ℝ, ∀ x : ℝ, f x ≠ 0 →
      Tendsto (fun n => deriv (deriv (a.g n)) (x : ℂ)) atTop (𝓝 (c : ℂ)))
    (hF : ∀ n : ℕ, Differentiable ℂ (F n))
    (hb : ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ n, ∀ z : ℂ, ‖z‖ ≤ R → ‖F n z‖ ≤ C)
    (he : ∀ n z, F n z = Q (a.F n) a.m z * Complex.exp
      (deriv (a.g n) 0 * z + deriv (deriv (a.g n)) 0 / 2 * z ^ 2)) :
    TendstoLocallyUniformlyOn F f L3.tail Set.univ := by
  obtain ⟨G, hG, ht⟩ := entire_limit hF hb
  have hG0 : G 0 = 1 := by
    refine tendsto_nhds_unique (ht.tendsto_at (Set.mem_univ (0 : ℂ))) ?_
    refine tendsto_const_nhds.congr (fun n => ?_)
    simp [he, Q]
  have hs : {z : ℂ | f z ≠ 0 ∧ G z ≠ 0} ∈ 𝓝 0 :=
    inter_mem ((hf.1 0).continuousAt.eventually_ne (by simp [h0]))
      ((hG 0).continuousAt.eventually_ne (by simp [hG0]))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hs (ball_mem_nhds 0 zero_lt_one))
  have hfn : ∀ z ∈ ball (0 : ℂ) r, f z ≠ 0 := fun _ hz => (hsub hz).1.1
  have hGn : ∀ z ∈ ball (0 : ℂ) r, G z ≠ 0 := fun _ hz => (hsub hz).1.2
  have hrad (n : ℕ) : ball (0 : ℂ) r ⊆ ball 0 (rad n) :=
    fun _ hz => ball_subset_ball (by simp [rad] : 1 ≤ rad n) (hsub hz).2
  have hFn (n : ℕ) : ∀ z ∈ ball (0 : ℂ) r, F n z ≠ 0 := by
    intro z hz
    rw [a.local_factor he n (hrad n hz)]
    exact mul_ne_zero (hfn z hz) (Complex.exp_ne_zero _)
  have hloc : TendstoLocallyUniformlyOn F G L3.tail (ball 0 r) := ht.mono (Set.subset_univ _)
  have hder := hloc.deriv (Eventually.of_forall fun n => (hF n).differentiableOn) isOpen_ball
  have hlog : TendstoLocallyUniformlyOn (fun n => logDeriv (F n)) (logDeriv G)
      L3.tail (ball 0 r) :=
    hder.div₀ hloc hG.deriv.continuous.continuousOn hG.continuous.continuousOn hGn
  have hlogd := hlog.deriv (Eventually.of_forall fun n =>
    (hF n).deriv.differentiableOn.div (hF n).differentiableOn (hFn n)) isOpen_ball
  suffices G = f by rwa [← this]
  refine identify hr hf.1 hG h0 hG0 hfn hGn ?_ ?_
  · have hz : (0 : ℂ) ∈ ball 0 r := mem_ball_self hr
    refine tendsto_nhds_unique (hlog.tendsto_at hz) ?_
    refine tendsto_const_nhds.congr (fun n => ?_)
    rw [a.local_slope hf.1 he n (hrad n hz) (hfn 0 hz)]
    simp
  · intro x hx
    obtain ⟨c, hc⟩ := hlim
    have hc0 : Tendsto (fun n => deriv (deriv (a.g n)) 0) atTop (𝓝 (c : ℂ)) := by
      simpa using hc 0 (by simp [h0])
    have hdelta := hc0.sub (hc x (hfn _ hx))
    rw [sub_self] at hdelta
    have hsum := (hdelta.mono_left L3.tail_le).const_add (deriv (logDeriv f) (x : ℂ))
    rw [add_zero] at hsum
    refine tendsto_nhds_unique (hlogd.tendsto_at hx) ?_
    exact hsum.congr (fun n =>
      (a.local_curvature hf.1 he n (hrad n hx) (hfn _ hx)).symm)

end
end NeonLean.L4.Cutoff
