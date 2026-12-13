module

public import Mathlib

@[expose] public section

/-!
# Jensen's lower bound for a circular log mean

The center is nonzero under f. Boundary zeros are allowed in the real-valued
circle integral of Jensen's formula. This lemma makes no pointwise assertion
about the log modulus at zeros.
-/

namespace NeonLean

open MeromorphicOn

/-- Every Jensen term is nonnegative on the disk. At the center the divisor
is zero, and outside the disk its extension by zero contributes nothing. -/
theorem circle_log_mean_le_of_analyticOnNhd {f : ℂ → ℂ} {z : ℂ} {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall z |r|)) (hz : f z ≠ 0) (hr : 0 ≤ r) :
    Real.log ‖f z‖ ≤ Real.circleAverage (fun w => Real.log ‖f w‖) z r := by
  rw [hf.circleAverage_log_norm hz]
  apply le_add_of_nonneg_left
  apply finsum_nonneg
  intro u
  by_cases hu : u ∈ Metric.closedBall z |r|
  · by_cases he : z = u
    · subst u
      rw [hf.divisor_apply (by simp), (hf z (by simp)).analyticOrderAt_eq_zero.mpr hz]
      simp
    refine mul_nonneg (mod_cast hf.divisor_nonneg ..) ?_
    have hzu : 0 < ‖z - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    rw [← div_eq_mul_inv]
    apply Real.log_nonneg
    rw [one_le_div hzu]
    simpa only [Metric.mem_closedBall, dist_eq_norm', abs_of_nonneg hr] using hu
  · simp [hu]

/-- An entire function at a nonzero value satisfies the circular mean
inequality on every positive radius, without a boundary nonvanishing condition. -/
theorem circle_log_mean_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z : ℂ} (hz : f z ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    Real.log ‖f z‖ ≤ Real.circleAverage (fun w => Real.log ‖f w‖) z r := by
  have ha := Complex.analyticOnNhd_univ_iff_differentiable.mpr hf
  exact circle_log_mean_le_of_analyticOnNhd (ha.mono (Set.subset_univ _)) hz hr.le

/-- The mean deficit estimate used in V5 §3. For a normalization f z = 1
the right hand side reduces to M. -/
theorem circle_log_deficit_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z : ℂ} (hz : f z ≠ 0)
    {r : ℝ} (hr : 0 < r) (M : ℝ) :
    Real.circleAverage (fun w => M - Real.log ‖f w‖) z r ≤ M - Real.log ‖f z‖ := by
  have ha := Complex.analyticOnNhd_univ_iff_differentiable.mpr hf
  have hi : CircleIntegrable (fun w => Real.log ‖f w‖) z r :=
    (ha.mono (Set.subset_univ _)).meromorphicOn.circleIntegrable_log_norm
  rw [Real.circleAverage_fun_sub (circleIntegrable_const M z r) hi, Real.circleAverage_const]
  exact sub_le_sub_left (circle_log_mean_le hf hz hr) M

end NeonLean
