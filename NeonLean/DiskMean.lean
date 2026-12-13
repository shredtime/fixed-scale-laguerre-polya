module

public import Mathlib
public import NeonLean.CircleMean
public import NeonLean.LogIntegrable

@[expose] public section

/-! From circles to disks by averaging rotations. Rotations preserve the
restricted area measure. Fubini then applies even to integrable logarithmic
singularities, without any continuity requirement at zeros. -/
namespace NeonLean
open MeasureTheory Metric Real InnerProductSpace
noncomputable section

private def spin (z : ℂ) (θ : ℝ) (w : ℂ) : ℂ :=
  z + _root_.rotation (Circle.exp θ) (w - z)

private theorem spin_preserves (z : ℂ) (r θ : ℝ) :
    MeasurePreserving (spin z θ) (volume.restrict (ball z r)) (volume.restrict (ball z r)) := by
  have h : MeasurePreserving (spin z θ) volume volume :=
    (measurePreserving_add_left volume z).comp
      ((_root_.rotation (Circle.exp θ)).measurePreserving.comp
        (measurePreserving_sub_right volume z))
  have hball : (spin z θ) ⁻¹' ball z r = ball z r := by
    ext w
    simp only [Set.mem_preimage, mem_ball, spin, dist_eq_norm, add_sub_cancel_left, LinearIsometryEquiv.norm_map]
  simpa only [hball] using h.restrict_preimage (measurableSet_ball (x := z) (ε := r))

private theorem spin_emb (z : ℂ) (θ : ℝ) : MeasurableEmbedding (spin z θ) := by
  have hi : Isometry (spin z θ) := by
    refine Isometry.of_dist_eq fun x y => ?_
    rw [spin, spin, dist_add_left, (_root_.rotation (Circle.exp θ)).isometry.dist_eq,
      dist_sub_right]
  exact hi.isClosedEmbedding.measurableEmbedding

private theorem spin_circle (u : ℂ → ℝ) (z w : ℂ) :
    circleAverage u z ‖w - z‖ =
      (2 * π)⁻¹ * ∫ θ in Set.Ioc 0 (2 * π), u (spin z θ w) := by
  rw [circleAverage_eq_integral_add (w - z).arg, smul_eq_mul,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have he (θ : ℝ) : circleMap z ‖w - z‖ (θ + (w - z).arg) = spin z θ w := by
    simp only [circleMap, spin, _root_.rotation_apply, Circle.coe_exp, Complex.ofReal_add,
      add_mul, Complex.exp_add]
    rw [mul_left_comm, Complex.norm_mul_exp_arg_mul_I]
  simp_rw [he]

/-- Rotational averaging preserves the integral on a disk. -/
theorem disk_rotation_average {u : ℂ → ℝ} {z : ℂ} {r : ℝ} (hm : Measurable u)
    (hu : IntegrableOn u (ball z r)) :
    IntegrableOn (fun w => circleAverage u z ‖w - z‖) (ball z r) ∧
    (∫ w in ball z r, circleAverage u z ‖w - z‖) = ∫ w in ball z r, u w := by
  let F : ℝ → ℂ → ℝ := fun θ w => u (spin z θ w)
  let μ := volume.restrict (Set.Ioc 0 (2 * π))
  let ν := volume.restrict (ball z r)
  have hmF : Measurable (Function.uncurry F) := by
    apply hm.comp (f := fun p : ℝ × ℂ => spin z p.1 p.2) (g := u)
    simp only [spin, _root_.rotation_apply, Circle.coe_exp]
    fun_prop
  have hn (θ : ℝ) : (∫ w, ‖F θ w‖ ∂ν) = ∫ w, ‖u w‖ ∂ν :=
    (spin_preserves z r θ).integral_comp (spin_emb z θ) (fun w => ‖u w‖)
  have hint : Integrable (Function.uncurry F) (μ.prod ν) := by
    refine (integrable_prod_iff hmF.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact .of_forall fun θ => (spin_preserves z r θ).integrable_comp_of_integrable hu
    · change Integrable (fun θ => ∫ w, ‖F θ w‖ ∂ν) μ
      simp_rw [hn]
      exact integrable_const _
  have hF (θ : ℝ) : (∫ w, F θ w ∂ν) = ∫ w, u w ∂ν :=
    (spin_preserves z r θ).integral_comp (spin_emb z θ) u
  simp_rw [spin_circle]
  constructor
  · exact hint.integral_prod_right.const_mul _
  · change (∫ w, (2 * π)⁻¹ * (∫ θ, F θ w ∂μ) ∂ν) = ∫ w, u w ∂ν
    rw [integral_const_mul, ← integral_integral_swap hint]
    simp_rw [hF]
    rw [integral_const]
    have hμ : μ.real Set.univ = 2 * π := by
      simp [μ, Measure.real, Real.pi_pos.le]
    rw [hμ, smul_eq_mul, inv_mul_cancel_left₀ Real.two_pi_pos.ne']

theorem disk_integral_const (z : ℂ) {r : ℝ} (hr : 0 < r) (c : ℝ) :
    (∫ _ : ℂ in ball z r, c) = π * r ^ 2 * c := by
  rw [setIntegral_const, smul_eq_mul, Measure.real, Complex.volume_ball,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le]
  simp [mul_comm]

/-- The harmonic disk mean follows from the harmonic circle mean. -/
theorem disk_harmonic_mean {u : ℂ → ℝ} {z : ℂ} {r : ℝ}
    (hu : HarmonicOnNhd u (closedBall z r)) (hr : 0 < r) :
    (∫ w in ball z r, u w) = π * r ^ 2 * u z := by
  classical
  let v := (closedBall z r).piecewise u (fun _ => 0)
  have hm : Measurable v :=
    hu.continuousOn.measurable_piecewise continuousOn_const measurableSet_closedBall
  have hv : Set.EqOn v u (closedBall z r) := Set.piecewise_eqOn _ _ _
  have hi : IntegrableOn v (ball z r) :=
    ((hu.continuousOn.congr hv).integrableOn_compact
      (isCompact_closedBall z r)).mono_set ball_subset_closedBall
  rw [← setIntegral_congr_fun measurableSet_ball (hv.mono ball_subset_closedBall),
    ← (disk_rotation_average hm hi).2, ← disk_integral_const z hr]
  apply setIntegral_congr_fun measurableSet_ball
  intro w hw
  have hrad : |‖w - z‖| ≤ r := by
    rw [abs_of_nonneg (norm_nonneg _), ← dist_eq_norm]
    exact (mem_ball.mp hw).le
  have hs := closedBall_subset_closedBall hrad (x := z)
  change circleAverage v z ‖w - z‖ = u z
  rw [circleAverage_congr_sphere (hv.mono (sphere_subset_closedBall.trans hs))]
  exact (hu.mono hs).circleAverage_eq

/-- Jensen at all positive radii, averaged over a disk. At the center itself
the degenerate circle contributes the central value by definition. -/
theorem disk_log_mean_le_of_integrable {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {z : ℂ} (hz : f z ≠ 0) {r : ℝ} (hr : 0 < r)
    (hi : IntegrableOn (fun w => Real.log ‖f w‖) (ball z r)) :
    π * r ^ 2 * Real.log ‖f z‖ ≤ ∫ w in ball z r, Real.log ‖f w‖ := by
  have hm : Measurable (fun w => Real.log ‖f w‖) := hf.continuous.norm.measurable.log
  obtain ⟨hint, he⟩ := disk_rotation_average hm hi
  rw [← disk_integral_const z hr, ← he]
  refine setIntegral_mono_on (integrableOn_const (measure_ball_lt_top.ne)) hint
    measurableSet_ball ?_
  intro w _
  by_cases hw : w = z
  · subst w
    simp
  · exact circle_log_mean_le hf hz (norm_sub_pos_iff.mpr hw)

/-- The center is nonvanishing. Zeros elsewhere on the disk are allowed. -/
theorem disk_log_mean_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 = 1)
    {z : ℂ} (hz : f z ≠ 0) {r : ℝ} (hr : 0 < r) :
    π * r ^ 2 * Real.log ‖f z‖ ≤ ∫ w in ball z r, Real.log ‖f w‖ :=
  disk_log_mean_le_of_integrable hf hz hr (disk_log_integrable hf h0 z r)

end
end NeonLean
