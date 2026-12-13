module

public import Mathlib

@[expose] public section

namespace NeonLean
open MeasureTheory Filter Metric
open scoped Topology

/-!
## Plane integrability of the logarithmic modulus

The real logarithm here is an almost-everywhere representative for integration.
The zero set is null by the identity theorem. No pointwise value at a zero is
assigned to the extended-real logarithmic modulus by these results.
-/

/-- The zero set of a normalized entire function has area zero. -/
theorem disk_log_ae_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 = 1) :
    ∀ᵐ w : ℂ ∂volume, f w ≠ 0 := by
  have ha : AnalyticOnNhd ℂ f Set.univ := fun w _ => hf.analyticAt w
  have hne := (ha.eqOn_zero_or_eventually_ne_zero_of_preconnected
    isPreconnected_univ).resolve_left (fun h => one_ne_zero (h0.symm.trans (h (Set.mem_univ 0))))
  simpa using (hne.filter_mono (ae_restrict_le_codiscreteWithin
    (μ := (volume : Measure ℂ)) MeasurableSet.univ))

/-- On the unit disk, the absolute logarithmic singularity is dominated by
the integrable planar power kernel with exponent minus one. -/
private theorem log_integrable_unit :
    IntegrableOn (fun w : ℂ => Real.log ‖w‖) (ball 0 1) := by
  apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1)
      (by norm_num [Complex.finrank_real_complex]) (by norm_num [Complex.finrank_real_complex])
  · filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos (norm_nonneg _)
      (mem_ball_zero_iff.mp hw).le), ← Real.log_inv, one_mul, Real.rpow_neg_one]
    exact Real.log_le_self (inv_nonneg.mpr (norm_nonneg _))
  · exact (measurable_id.norm.log).aestronglyMeasurable

private theorem log_integrable_translated (a : ℂ) :
    IntegrableOn (fun w : ℂ => Real.log ‖w - a‖) (ball a 1) := by
  have h := ((measurePreserving_sub_right volume a).integrableOn_comp_preimage
    (Homeomorph.subRight a).measurableEmbedding).mpr log_integrable_unit
  apply h.mono_set
  intro w hw
  exact mem_ball_zero_iff.mpr (by simpa only [mem_ball, dist_eq_norm] using hw)

/-- Factor the analytic germ into a finite power and a nonvanishing analytic
factor. The logarithm of the latter is bounded on a small closed disk. -/
theorem locallyIntegrable_log_norm {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 = 1) :
    LocallyIntegrable (fun w => Real.log ‖f w‖) volume := by
  intro a
  have ha : AnalyticOnNhd ℂ f Set.univ := fun w _ => hf.analyticAt w
  have hnot : ¬∀ᶠ w in 𝓝 a, f w = 0 := by
    intro h
    have he := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ a) h
    exact one_ne_zero (h0.symm.trans (he (Set.mem_univ 0)))
  obtain ⟨n, g, hg, hg0, he⟩ :=
    (hf.analyticAt a).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hnot
  have hgood : ∀ᶠ w in 𝓝 a,
      w ∈ ball a 1 ∧ AnalyticAt ℂ g w ∧ g w ≠ 0 ∧ f w = (w - a) ^ n * g w := by
    filter_upwards [ball_mem_nhds a one_pos, hg.eventually_analyticAt,
      hg.continuousAt.eventually_ne hg0, he] with w hw hwg hn heq
    exact ⟨hw, hwg, hn, heq⟩
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.eventually_iff.mp hgood
  refine ⟨closedBall a r, closedBall_mem_nhds a hr, ?_⟩
  have hc : ContinuousOn g (closedBall a r) :=
    fun _ hw => (hs hw).2.1.continuousAt.continuousWithinAt
  have hlog := (hc.norm.log (fun w hw => norm_ne_zero_iff.mpr (hs hw).2.2.1)).integrableOn_compact
    (μ := volume) (isCompact_closedBall a r)
  have hsing := (log_integrable_translated a).mono_set
    (show closedBall a r ⊆ ball a 1 from fun _ hw => (hs hw).1)
  have hint := Integrable.add (Integrable.const_mul hsing (n : ℝ)) hlog
  apply Integrable.congr hint
  filter_upwards [ae_restrict_mem measurableSet_closedBall,
    ae_restrict_of_ae (disk_log_ae_ne_zero hf h0)] with w hw hn
  obtain ⟨_, _, hgw, hew⟩ := hs hw
  have hpow : (w - a) ^ n ≠ 0 := left_ne_zero_of_mul (hew ▸ hn : (w - a) ^ n * g w ≠ 0)
  change (n : ℝ) * Real.log ‖w - a‖ + Real.log ‖g w‖ = Real.log ‖f w‖
  rw [hew, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hpow) (norm_ne_zero_iff.mpr hgw),
    norm_pow, Real.log_pow]

/-- Integrability on every open disk for plane Lebesgue measure. -/
theorem disk_log_integrable {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 = 1)
    (z : ℂ) (r : ℝ) :
    IntegrableOn (fun w => Real.log ‖f w‖) (ball z r) :=
  ((locallyIntegrable_log_norm hf h0).integrableOn_isCompact
    (isCompact_closedBall z r)).mono_set ball_subset_closedBall

end NeonLean
