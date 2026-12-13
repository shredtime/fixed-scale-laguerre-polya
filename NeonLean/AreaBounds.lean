module

public import NeonLean.DiskMean
public import NeonLean.LogIntegrable

@[expose] public section

/-!
## Disk estimates by the area of a deficit

A bound on the positive part of a normalized log modulus also controls
its negative integral on every smaller disk. All integrals below use
the real, almost-everywhere representative. At point evaluations a
zero is either excluded or treated explicitly.
-/

namespace NeonLean
open MeasureTheory Metric InnerProductSpace

private theorem disk_subset_origin {z : ℂ} {r R : ℝ} (hz : ‖z‖ + r ≤ R) :
    ball z r ⊆ ball (0 : ℂ) R := by
  apply ball_subset_ball'
  rwa [dist_zero_right, add_comm]

private theorem disk_area_scale {r : ℝ} (hr : 0 < r) (R B : ℝ) :
    Real.pi * r ^ 2 * ((R / r) ^ 2 * B) = Real.pi * R ^ 2 * B := by
  field_simp

/-- The area deficit on a subdisk is bounded by the deficit on the
whole disk. This works for any integrable function of nonnegative mean. -/
theorem disk_integral_lower_of_nonneg_mean {u : ℂ → ℝ}
    {z : ℂ} {r R B : ℝ} (hr : 0 < r) (hR : 0 < R) (hz : ‖z‖ + r ≤ R)
    (hB : 0 ≤ B) (hub : ∀ w ∈ ball (0 : ℂ) R, u w ≤ B)
    (hi : IntegrableOn u (ball (0 : ℂ) R))
    (hmean : 0 ≤ ∫ w in ball (0 : ℂ) R, u w) :
    -(Real.pi * R ^ 2) * B ≤ ∫ w in ball z r, u w := by
  have hs := disk_subset_origin hz
  have hc : IntegrableOn (fun _ => B) (ball (0 : ℂ) R) :=
    integrableOn_const measure_ball_lt_top.ne
  have hp : 0 ≤ᵐ[volume.restrict (ball (0 : ℂ) R)] (fun w => B - u w) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    exact sub_nonneg.mpr (hub w hw)
  have hm := setIntegral_mono_set (hc.sub hi) hp
    (show ball z r ≤ᵐ[volume] ball (0 : ℂ) R from Filter.Eventually.of_forall fun _ => @hs _)
  change (∫ w in ball z r, B - u w) ≤ ∫ w in ball (0 : ℂ) R, B - u w at hm
  rw [integral_sub (hc.mono_set hs) (hi.mono_set hs), integral_sub hc hi,
    disk_integral_const z hr, disk_integral_const 0 hR] at hm
  have hp' : 0 ≤ Real.pi * r ^ 2 * B := by positivity
  linarith only [hp', hmean, hm]

/-- A normalized entire function has nonnegative logarithmic mean at the
origin. The integral on an interior disk can therefore be bounded below. -/
theorem disk_log_integral_lower {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h0 : f 0 = 1) {z : ℂ} {r R B : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hz : ‖z‖ + r ≤ R) (hB : 0 ≤ B)
    (hub : ∀ w ∈ ball (0 : ℂ) R, Real.log ‖f w‖ ≤ B) :
    -(Real.pi * R ^ 2) * B ≤ ∫ w in ball z r, Real.log ‖f w‖ := by
  refine disk_integral_lower_of_nonneg_mean hr hR hz hB hub
    (disk_log_integrable hf h0 0 R) ?_
  have hj := disk_log_mean_le hf h0 (show f 0 ≠ 0 by simp [h0]) hR
  simpa only [h0, norm_one, Real.log_one, mul_zero] using hj

/-- At a zero-free closed disk the area mean equals the value at its
center, so the integral estimate gives a pointwise bound. -/
theorem disk_log_lower {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h0 : f 0 = 1) {z : ℂ} {r R B : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hz : ‖z‖ + r ≤ R) (hB : 0 ≤ B)
    (hub : ∀ w ∈ ball (0 : ℂ) R, Real.log ‖f w‖ ≤ B)
    (hnz : ∀ w ∈ closedBall z r, f w ≠ 0) :
    -(R / r) ^ 2 * B ≤ Real.log ‖f z‖ := by
  have hu : HarmonicOnNhd (fun w => Real.log ‖f w‖) (closedBall z r) :=
    fun w hw => (hf.analyticAt w).harmonicAt_log_norm (hnz w hw)
  have h := disk_log_integral_lower hf h0 hr hR hz hB hub
  rw [disk_harmonic_mean hu hr] at h
  apply le_of_mul_le_mul_left _ (show 0 < Real.pi * r ^ 2 by positivity)
  rw [neg_mul, mul_neg, disk_area_scale hr, ← neg_mul]
  exact h

/-- The large disk has a weighted logarithmic bound away from both
zero sets. Their area is zero. Integrating on the smaller disk and
using the Jensen inequality for the other factor yields this upper bound. -/
theorem disk_log_mixed_upper {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h0 : f 0 = 1) {z : ℂ} {r R B : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hz : ‖z‖ + r ≤ R) (hB : 0 ≤ B)
    (hub : ∀ w ∈ ball (0 : ℂ) R, Real.log ‖f w‖ ≤ B)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hg0 : g 0 = 1) {k A : ℝ}
    (hk : 1 ≤ k) (hA : 0 ≤ A)
    (hmix : ∀ w ∈ ball (0 : ℂ) R, f w ≠ 0 → g w ≠ 0 →
      k * Real.log ‖g w‖ + Real.log ‖f w‖ ≤ A) :
    Real.log ‖g z‖ ≤ A + (R / r) ^ 2 * B := by
  have hpos : 0 ≤ A + (R / r) ^ 2 * B := by positivity
  by_cases hgz : g z = 0
  · simpa only [hgz, norm_zero, Real.log_zero] using hpos
  have hs := disk_subset_origin hz
  have hfi := disk_log_integrable hf h0 z r
  have hgi := disk_log_integrable hg hg0 z r
  have hkgi : Integrable (fun w => k * Real.log ‖g w‖) (volume.restrict (ball z r)) :=
    Integrable.const_mul hgi k
  have hc : IntegrableOn (fun _ => A) (ball z r) :=
    integrableOn_const measure_ball_lt_top.ne
  have hi : (∫ w in ball z r, k * Real.log ‖g w‖ + Real.log ‖f w‖) ≤
      ∫ _ : ℂ in ball z r, A := by
    apply integral_mono_ae (hkgi.add hfi) hc
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (disk_log_ae_ne_zero hf h0),
      ae_restrict_of_ae (disk_log_ae_ne_zero hg hg0)] with w hw hwf hwg
    exact hmix w (hs hw) hwf hwg
  rw [integral_add hkgi hfi, integral_const_mul, disk_integral_const z hr] at hi
  have hl := disk_log_integral_lower hf h0 hr hR hz hB hub
  have hgmean := disk_log_mean_le hg hg0 hgz hr
  have hkg := mul_le_mul_of_nonneg_left hgmean (zero_le_one.trans hk)
  have hkle : k * Real.log ‖g z‖ ≤ A + (R / r) ^ 2 * B := by
    apply le_of_mul_le_mul_left _ (show 0 < Real.pi * r ^ 2 by positivity)
    rw [mul_add, disk_area_scale hr]
    linarith only [hi, hl, hkg]
  rcases le_total (Real.log ‖g z‖) 0 with hneg | hnonneg
  · exact hneg.trans hpos
  · exact (le_mul_of_one_le_left hnonneg hk).trans hkle

end NeonLean
