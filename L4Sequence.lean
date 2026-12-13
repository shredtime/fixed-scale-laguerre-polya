import NeonLean.L4

/-! An independent strengthening of L4. Recover ordinary locally uniform
convergence of the explicit signed cutoff products, even with the final
Gaussian parameter held fixed. Outside a finite set of factors, the linear
correction leaves a summable logarithm. This argument is downstream of the
characterization and is not used to prove LP membership. -/
namespace NeonLean.L4.Cutoff
open Filter Metric Recurrence
open scoped Topology
noncomputable section

variable {f : ℂ → ℂ} (a : Cutoff f) {bs : List ℝ}

private def correction (z : ℂ) (t : ℝ) : ℂ :=
  (a.m t : ℂ) * (Complex.log (1 - z / t) + z / t)

private theorem correction_bound {v : ℂ} (hv : ‖v‖ ≤ 1 / 2) :
    ‖Complex.log (1 - v) + v‖ ≤ ‖v‖ ^ 2 := by
  have h := Complex.norm_log_one_add_sub_self_le
    (show ‖-v‖ < 1 by rw [norm_neg]; linarith)
  rw [norm_neg, ← sub_eq_add_neg, sub_neg_eq_add] at h
  have hi : (1 - ‖v‖)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - ‖v‖)]
    linarith
  linarith only [h, mul_le_mul_of_nonneg_left hi (sq_nonneg ‖v‖)]

private theorem correction_sum (hf : IsRealEntire f) (z : ℂ)
    (hs : Summable (fun t : ℝ => (a.m t : ℝ) / t ^ 2)) :
    Summable (a.correction z) := by
  obtain ⟨k, hk⟩ := (rad_top.eventually (eventually_gt_atTop (2 * ‖z‖))).exists
  apply Summable.of_norm_bounded_eventually (hs.mul_left (‖z‖ ^ 2))
  filter_upwards [(a.F k).finite_toSet.compl_mem_cofinite] with t ht
  by_cases hz : f t = 0
  · have hlarge : rad k < |t| := lt_of_not_ge fun h => ht ((a.mem k t).mpr ⟨hz, h⟩)
    have hv : ‖z / t‖ ≤ 1 / 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ ((rad_pos k).trans hlarge)]
      linarith
    rw [correction, norm_mul, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (correction_bound hv) (Nat.cast_nonneg (a.m t))).trans_eq ?_
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
    ring
  · simp [correction, a.multiplicity_zero hf hz]

private theorem correction_limit (hf : IsRealEntire f) (z : ℂ)
    (hs : Summable (fun t : ℝ => (a.m t : ℝ) / t ^ 2)) :
    Tendsto (fun n => ∑ t ∈ a.F n, a.correction z t) atTop (𝓝 (∑' t, a.correction z t)) := by
  have h : Tendsto (fun s : Finset ℝ => ∑ t ∈ s, a.correction z t) atTop
      (𝓝 (∑' t, a.correction z t)) := (a.correction_sum hf z hs).hasSum
  intro U hU
  obtain ⟨s, hs'⟩ := eventually_atTop.mp (h.eventually hU)
  have he : ∀ᶠ n in atTop, ∀ t ∈ s, |t| ≤ rad n :=
    (eventually_all_finset s).mpr fun t _ => rad_top.eventually (eventually_ge_atTop |t|)
  change ∀ᶠ n in atTop, (∑ t ∈ a.F n, a.correction z t) ∈ U
  filter_upwards [he] with n hn
  have hu : (∑ t ∈ a.F n, a.correction z t) = ∑ t ∈ s ∪ a.F n, a.correction z t := by
    apply Finset.sum_subset Finset.subset_union_right
    intro t ht htf
    have hm := (Finset.mem_union.mp ht).resolve_right htf
    have hne : f t ≠ 0 := fun h => htf ((a.mem n t).mpr ⟨h, hn t hm⟩)
    simp [correction, a.multiplicity_zero hf hne]
  rw [hu]
  exact hs' _ Finset.subset_union_left

private theorem correction_identity (h0 : f 0 = 1) (z : ℂ) (hz : f z ≠ 0) (n : ℕ) :
    a.approximant n z = Complex.exp ((∑ t ∈ a.F n, a.correction z t) +
      ↑(deriv f 0).re * z + ↑(a.D n 0 / 2) * z ^ 2) := by
  have hq : Q (a.F n) a.m z =
      Complex.exp (∑ t ∈ a.F n, (a.m t : ℂ) * Complex.log (1 - z / t)) := by
    rw [Complex.exp_sum, Q]
    apply Finset.prod_congr rfl
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (a.ne_zero h0 ht)
    have hne : 1 - z / t ≠ 0 := by
      intro he
      have he' := (div_eq_one_iff_eq ht0).mp (sub_eq_zero.mp he).symm
      exact hz (he'.symm ▸ (a.mem n t).mp ht |>.1)
    rw [Complex.exp_nat_mul, Complex.exp_log hne]
  rw [approximant, hq, ← Complex.exp_add, slopeCoeff, Complex.ofReal_add, Complex.ofReal_sum]
  simp only [correction, mul_add, Finset.sum_add_distrib, Complex.ofReal_div, Complex.ofReal_natCast,
    add_mul, Finset.sum_mul, mul_div_assoc', div_mul_eq_mul_div]
  congr 1
  ring

private theorem pointwise (hf : IsRealEntire f) (h0 : f 0 = 1)
    (hp : ∀ x : ℝ, f x ≠ 0 → EvenTest bs (normalizedPair f x)) (z : ℂ) :
    Tendsto (fun n => a.approximant n z) atTop (𝓝 (f z)) := by
  by_cases hz : f z = 0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [rad_top.eventually (eventually_gt_atTop ‖z‖)] with n hn
    have hk : a.K n z ≠ 0 := by
      rw [← a.exp n z (mem_ball_zero_iff.mpr hn)]
      exact Complex.exp_ne_zero _
    have hq := (mul_eq_zero.mp ((a.fac n z).symm.trans hz)).resolve_right hk
    simp [approximant, hq, hz]
  have hzero : f ↑(0 : ℝ) ≠ 0 := by simp [h0]
  obtain ⟨hs, _, hd⟩ := a.gaussian hf h0 0 hzero (hp 0 hzero)
  simp only [sub_zero] at hs
  have hc := (a.correction_limit hf z hs).add_const (↑(deriv f 0).re * z)
  have hd' := (Complex.continuous_ofReal.tendsto _).comp (hd.div_const 2)
  have ht := (Complex.continuous_exp.tendsto _).comp (hc.add (hd'.mul_const (z ^ 2)))
  have hex : ∃ w : ℂ, Tendsto (fun n => a.approximant n z) atTop (𝓝 w) :=
    ⟨_, ht.congr (fun n => (a.correction_identity h0 z hz n).symm)⟩
  obtain ⟨w, hw⟩ := hex
  have heq := tendsto_nhds_unique (hw.mono_left L3.tail_le)
    ((a.convergence hf h0 hp).tendsto_at (Set.mem_univ z))
  rwa [heq] at hw

theorem ordinary_convergence (hf : IsRealEntire f) (h0 : f 0 = 1)
    (hp : ∀ x : ℝ, f x ≠ 0 → EvenTest bs (normalizedPair f x)) :
    TendstoLocallyUniformlyOn a.approximant f atTop Set.univ := by
  obtain ⟨c, hc, hd⟩ := a.origin_bounds hf h0 hp
  refine L3.locallyUniform_of_pointwise isOpen_univ
    (fun n => (a.approximant_entire n).differentiableOn) ?_ (fun z _ => a.pointwise hf h0 hp z)
  intro z _
  obtain ⟨C, hC⟩ := a.approx_bound h0 (deriv f 0).re c hc hd (‖z‖ + 1) (by positivity)
  refine ⟨1, C, zero_lt_one, fun n w hw => hC n w ?_⟩
  linarith only [norm_sub_norm_le w z, mem_ball_iff_norm.mp hw]

/-- The exponent of the Gaussian is now independent of the cutoff. -/
def fixedGaussian (γ : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  Q (a.F n) a.m z * Complex.exp (↑(a.slopeCoeff n) * z - ↑γ * z ^ 2)

theorem fixed_convergence (hf : IsRealEntire f) (h0 : f 0 = 1)
    (hp : ∀ x : ℝ, f x ≠ 0 → EvenTest bs (normalizedPair f x))
    {γ : ℝ} (hγ : a.coeff 0 = -2 * γ) :
    TendstoLocallyUniformly (a.fixedGaussian γ) f atTop := by
  have hzero : f ↑(0 : ℝ) ≠ 0 := by simp [h0]
  have hd := (a.gaussian hf h0 0 hzero (hp 0 hzero)).2.2
  let δ (n : ℕ) : ℂ := ↑(-γ - a.D n 0 / 2)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have he := (Complex.continuous_ofReal.tendsto _).comp ((hd.div_const 2).const_sub (-γ))
    rw [show -γ - a.coeff 0 / 2 = 0 by rw [hγ]; ring, Complex.ofReal_zero] at he
    exact he
  let E (n : ℕ) (z : ℂ) := Complex.exp (δ n * z ^ 2)
  have he : TendstoLocallyUniformly E (1 : ℂ → ℂ) atTop := by
    apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
    intro z
    let l := (atTop : Filter ℕ) ×ˢ 𝓝 z
    have hs : Tendsto Prod.snd l (𝓝 z) := tendsto_snd
    have hn : Tendsto Prod.fst l atTop := tendsto_fst
    have h := (Complex.continuous_exp.tendsto _).comp ((hδ.comp hn).mul (hs.pow 2))
    rw [zero_mul, Complex.exp_zero] at h
    exact ((tendsto_const_nhds (x := (1 : ℂ))).prodMk_nhds h).mono_right
      (nhds_le_uniformity _)
  have heq : a.fixedGaussian γ = a.approximant * E := by
    funext n z
    simp only [fixedGaussian, Pi.mul_apply, approximant, E, δ, mul_assoc, ← Complex.exp_add,
      Complex.ofReal_sub, Complex.ofReal_neg]
    congr 2
    ring
  rw [heq]
  simpa only [mul_one] using
    (tendstoLocallyUniformlyOn_univ.mp (a.ordinary_convergence hf h0 hp)).mul₀ he
      hf.1.continuous (continuous_const (y := (1 : ℂ)))

end
end NeonLean.L4.Cutoff

namespace NeonLean
open L4 Filter

/-- The ordinary signed-product exhaustion for normalized real entire input.
No zero, growth, order, or summability hypotheses are required. -/
theorem TestNonneg.ordinary_exhaustion {bs : List ℝ} {r : ℕ} {f : ℂ → ℂ}
    (ht : TestNonneg bs r f) (hb : Admissible bs) (hf : IsRealEntire f) (h0 : f 0 = 1) :
    ∃ (a : Cutoff f) (γ : ℝ), 0 ≤ γ ∧
      (∀ x : ℝ, f x ≠ 0 →
        Summable (fun t : ℝ => (a.m t : ℝ) / (t - x) ^ 2) ∧ a.coeff x = -2 * γ) ∧
      TendstoLocallyUniformly a.approximant f atTop ∧
      (∀ n, InLP (a.fixedGaussian γ n)) ∧
      TendstoLocallyUniformly (a.fixedGaussian γ) f atTop := by
  obtain ⟨a, γ, hγ, hx, _⟩ := ht.gaussian_exhaustion hb hf h0
  obtain ⟨cs, hp⟩ := ht.all_pairs hb hf
  refine ⟨a, γ, hγ, fun x h => ⟨(hx x h).1, (hx x h).2.1⟩,
    tendstoLocallyUniformlyOn_univ.mp (a.ordinary_convergence hf h0 hp), ?_,
    a.fixed_convergence hf h0 hp (hx 0 (by simp [h0])).2.1⟩
  intro n
  change InLP (fun z : ℂ => Q (a.F n) a.m z *
    Complex.exp (↑(a.slopeCoeff n) * z - ↑γ * z ^ 2))
  simpa only [Complex.ofReal_neg, neg_mul, sub_eq_add_neg] using
    approx_inLP (a.F n) a.m (fun _ ht => a.ne_zero h0 ht) (a.slopeCoeff n) (-γ)
      (neg_nonpos.mpr hγ)

#check TestNonneg.ordinary_exhaustion
#print axioms TestNonneg.ordinary_exhaustion
end NeonLean
