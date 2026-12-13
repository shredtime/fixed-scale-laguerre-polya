module

public import NeonLean.L3.Profile

@[expose] public section

/-! Harmonic minorants along the punctured real axis. -/
namespace NeonLean.L3
open Filter InnerProductSpace Metric
open scoped Topology ComplexConjugate
noncomputable section

/-- The symmetric part of the upper and lower branches near a positive real point. -/
private def branch (ρ A : ℝ) (z : ℂ) : ℂ :=
  (↑(A * Real.cos (ρ * Real.pi / 2)) : ℂ) * z ^ (ρ : ℂ)

private theorem branch_gap (ρ A : ℝ) {z : ℂ} (hx : 0 < z.re) (hy : 0 ≤ z.im) :
    profile ρ A z = (branch ρ A z).re +
      A * ‖z‖ ^ ρ * Real.sin (ρ * Real.pi / 2) * Real.sin (z.arg * ρ) := by
  have hz : z ≠ 0 := by
    intro he
    simp [he] at hx
  have harg : (-Complex.I * z).arg = (-Complex.I).arg + z.arg := by
    refine Complex.arg_mul (neg_ne_zero.mpr Complex.I_ne_zero) hz ?_
    rw [Complex.arg_neg_I]
    constructor
    · linarith [Real.pi_pos, Complex.arg_nonneg_iff.mpr hy]
    · linarith [Real.pi_pos, Complex.arg_le_pi z]
  rw [profile_upper ρ A hy, mul_comm _ (A : ℂ), Complex.re_ofReal_mul,
    Complex.cpow_ofReal_re, harg, Complex.arg_neg_I, norm_mul, norm_neg,
    Complex.norm_I, one_mul, branch, Complex.re_ofReal_mul, Complex.cpow_ofReal_re,
    show (-(Real.pi / 2) + z.arg) * ρ = z.arg * ρ - ρ * Real.pi / 2 by ring, Real.cos_sub]
  ring

private theorem positive_support {ρ A x : ℝ} (hr : 0 < ρ) (hA : 0 < A)
    (hs : 0 ≤ Real.sin (ρ * Real.pi / 2)) (hx : 0 < x) :
    AnalyticAt ℂ (branch ρ A) (x : ℂ) ∧ (branch ρ A x).re = profile ρ A x ∧
    ∀ᶠ z in 𝓝 (x : ℂ), (branch ρ A z).re ≤ profile ρ A z := by
  have hslit : (x : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hx)
  refine ⟨analyticAt_const.mul (analyticAt_id.cpow analyticAt_const hslit), ?_, ?_⟩
  · rw [branch_gap ρ A (z := ↑x) hx le_rfl, Complex.arg_ofReal_of_nonneg hx.le]
    simp
  have hu : ∀ᶠ z in 𝓝 (x : ℂ), 0 < z.re ∧
      (0 ≤ z.im → (branch ρ A z).re ≤ profile ρ A z) := by
    have harg : ∀ᶠ z in 𝓝 (x : ℂ), z.arg * ρ < Real.pi :=
      ((Complex.continuousAt_arg hslit).mul continuousAt_const).eventually_lt continuousAt_const
        (by simpa [Complex.arg_ofReal_of_nonneg hx.le] using Real.pi_pos)
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hx), harg]
      with z hz ha
    refine ⟨hz, fun hy => ?_⟩
    rw [branch_gap ρ A hz hy]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg
      (mul_nonneg hA.le (Real.rpow_nonneg (norm_nonneg z) ρ)) hs)
      (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg (Complex.arg_nonneg_iff.mpr hy) hr.le) ha.le))
  have hc : Tendsto (fun z : ℂ => conj z) (𝓝 (x : ℂ)) (𝓝 (x : ℂ)) := by
    simpa only [Complex.conj_ofReal] using Complex.continuous_conj.tendsto (x : ℂ)
  filter_upwards [hu, hc.eventually hu] with z hz hzc
  rcases le_total 0 z.im with hy | hy
  · exact hz.2 hy
  have he : (branch ρ A (conj z)).re = (branch ρ A z).re := by
    have harg := Complex.slitPlane_arg_ne_pi (Complex.mem_slitPlane_iff.mpr (Or.inl hz.1))
    simp only [branch, Complex.conj_cpow z _ harg, Complex.conj_ofReal,
      Complex.re_ofReal_mul, Complex.conj_re]
  rw [← he, ← profile_conj ρ A z]
  exact hzc.2 (by simpa using hy)

private theorem real_support {ρ A x : ℝ} (hr : 0 < ρ) (hA : 0 < A)
    (hs : 0 ≤ Real.sin (ρ * Real.pi / 2)) (hx : x ≠ 0) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H (x : ℂ) ∧ (H x).re = profile ρ A x ∧
      ∀ᶠ z in 𝓝 (x : ℂ), (H z).re ≤ profile ρ A z := by
  rcases lt_or_gt_of_ne hx with hn | hp
  · obtain ⟨ha, he, hl⟩ := positive_support hr hA hs (neg_pos.mpr hn)
    rw [Complex.ofReal_neg] at ha he hl
    refine ⟨branch ρ A ∘ (fun z : ℂ => -z), ha.comp analyticAt_id.neg,
      he.trans (profile_even ρ A _), ?_⟩
    filter_upwards [(continuous_neg.tendsto (x : ℂ)).eventually hl] with z hz
    exact hz.trans_eq (profile_even ρ A _)
  exact ⟨branch ρ A, positive_support hr hA hs hp⟩

/-- The local circle sub-mean inequality across the punctured real axis.
The minorant touches at the center and also works when the sine vanishes. -/
theorem profile_boundary {ρ A x : ℝ} (hp : 0 < ρ) (hA : 0 < A)
    (hs : 0 ≤ Real.sin (ρ * Real.pi / 2)) (hx : x ≠ 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, profile ρ A x ≤ Real.circleAverage (profile ρ A) (x : ℂ) r := by
  obtain ⟨H, ha, he, hl⟩ := real_support hp hA hs hx
  obtain ⟨ε, hε, hb⟩ := nhds_basis_closedBall.mem_iff.mp (ha.harmonicAt_re.eventually.and hl)
  refine (nhdsGT_basis (0 : ℝ)).eventually_iff.mpr ⟨ε, hε, ?_⟩
  intro r hr'
  have hsub : closedBall (x : ℂ) |r| ⊆ closedBall (x : ℂ) ε :=
    closedBall_subset_closedBall (by rw [abs_of_pos hr'.1]; exact hr'.2.le)
  have hh : HarmonicOnNhd (fun z => (H z).re) (closedBall (x : ℂ) |r|) :=
    fun _ hz => (hb (hsub hz)).1
  calc
    profile ρ A x = (H x).re := he.symm
    _ = Real.circleAverage (fun z => (H z).re) (x : ℂ) r := hh.circleAverage_eq.symm
    _ ≤ _ := Real.circleAverage_mono (hh.continuousOn.mono sphere_subset_closedBall).circleIntegrable'
      (profile_continuous hp A).continuousOn.circleIntegrable'
      (fun _ hz => (hb (hsub (sphere_subset_closedBall hz))).2)

end
end NeonLean.L3
