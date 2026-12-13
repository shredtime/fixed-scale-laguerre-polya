module

public import NeonLean.L3.Tests

@[expose] public section

/-! Continuous extension of the homogeneous profile across the real axis.
Complex powers are only evaluated in the closed right half-plane. -/
namespace NeonLean.L3
open Filter InnerProductSpace
open scoped Topology ComplexConjugate
noncomputable section

/-- Fold the lower half-plane into the upper and rotate to the right.
The exponent is real, and the amplitude is outside the complex power. -/
def profile (ρ A : ℝ) (z : ℂ) : ℝ :=
  (((↑|z.im| - Complex.I * ↑z.re : ℂ) ^ (ρ : ℂ)) * (A : ℂ)).re

theorem profile_axis (ρ A : ℝ) : profile ρ A Complex.I = A := by
  simp [profile]

theorem profile_conj (ρ A : ℝ) (z : ℂ) : profile ρ A (star z) = profile ρ A z := by
  simp [profile]

theorem profile_even (ρ A : ℝ) : Function.Even (profile ρ A) := by
  intro z
  let u := (↑|z.im| - Complex.I * ↑z.re : ℂ)
  have hu : u.arg ≠ Real.pi := by
    intro he
    have hn := (Complex.arg_eq_pi_iff.mp he).1
    have hn' : 0 ≤ u.re := by simp [u]
    exact hn.not_ge hn'
  have he : (↑|(-z).im| - Complex.I * ↑(-z).re : ℂ) = conj u := by
    simp [u]
  unfold profile
  rw [he, Complex.conj_cpow u _ hu, Complex.conj_ofReal]
  simp [u]

theorem profile_homogeneous (ρ A : ℝ) {t : ℝ} (ht : 0 < t) (z : ℂ) :
    profile ρ A (↑t * z) = t ^ ρ * profile ρ A z := by
  let u := (↑|z.im| - Complex.I * ↑z.re : ℂ)
  have harg : (t : ℂ).arg + u.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    simpa only [Complex.arg_ofReal_of_nonneg ht.le, zero_add] using Complex.arg_mem_Ioc u
  have he : (↑|((t : ℂ) * z).im| - Complex.I * ↑((t : ℂ) * z).re : ℂ) =
      (t : ℂ) * u := by
    simp [u, abs_mul, abs_of_pos ht]
    ring
  unfold profile
  rw [he, Complex.mul_cpow harg, ← Complex.ofReal_cpow ht.le, mul_assoc,
    Complex.re_ofReal_mul]

/-- At the origin continuity uses positivity of the exponent. Elsewhere
the folded variable stays away from the cut. -/
theorem profile_continuous {ρ : ℝ} (hρ : 0 < ρ) (A : ℝ) :
    Continuous (profile ρ A) := by
  let u : ℂ → ℂ := fun z => ↑|z.im| - Complex.I * ↑z.re
  have hu : Continuous u := by unfold u; fun_prop
  have hc : Continuous (fun z => u z ^ (ρ : ℂ)) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hz : 0 ≤ (u z).re := by simp [u]
    exact (Complex.continuousAt_cpow_const_of_re_pos (Or.inl hz)
      (show 0 < (ρ : ℂ).re from hρ)).comp (hu.continuousAt)
  exact Complex.continuous_re.comp (hc.mul continuous_const)

theorem profile_upper (ρ A : ℝ) {z : ℂ} (hz : 0 ≤ z.im) :
    profile ρ A z = (((-Complex.I * z) ^ (ρ : ℂ)) * (A : ℂ)).re := by
  have he : (↑z.im - Complex.I * ↑z.re : ℂ) = -Complex.I * z := by
    apply Complex.ext <;> simp
  rw [profile, abs_of_nonneg hz, he]

/-- The angular formula gives harmonicity on both open half-planes. -/
theorem profile_harmonic (ρ A : ℝ) :
    HarmonicOnNhd (profile ρ A) {z : ℂ | z.im ≠ 0} := by
  intro z hz
  have hh (b : ℂ) (hb : 0 < (b * z).re) :
      HarmonicAt (fun w => ((b * w) ^ (ρ : ℂ) * (A : ℂ)).re) z := by
    have ha : AnalyticAt ℂ (fun w => (b * w) ^ (ρ : ℂ) * (A : ℂ)) z :=
      ((analyticAt_const.mul analyticAt_id).cpow analyticAt_const
        (Complex.mem_slitPlane_iff.mpr (Or.inl hb))).mul analyticAt_const
    exact ha.harmonicAt_re
  rcases lt_or_gt_of_ne (show z.im ≠ 0 from hz) with hn | hp
  · refine (harmonicAt_congr_nhds ?_).mpr (hh Complex.I (by simp [hn]))
    filter_upwards [Complex.continuous_im.continuousAt.eventually (gt_mem_nhds hn)] with w hw
    rw [← profile_even ρ A w, profile_upper ρ A (z := -w) (by simpa using (le_of_lt hw)),
      neg_mul_neg]
  · refine (harmonicAt_congr_nhds ?_).mpr (hh (-Complex.I) (by simpa using hp))
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hp)] with w hw
    exact profile_upper ρ A (le_of_lt hw)

private theorem profile_plus (ρ A x : ℝ) {b : ℝ} (hb : 0 < b) {w : ℂ} (hw : 0 < w.re) :
    profile ρ A (↑x + Complex.I * ↑b * w) =
      (((↑b * w - Complex.I * ↑x) ^ (ρ : ℂ)) * (A : ℂ)).re := by
  have him : 0 ≤ ((x : ℂ) + Complex.I * b * w).im := by
    simpa using (mul_pos hb hw).le
  have he : -Complex.I * (↑x + Complex.I * ↑b * w) = ↑b * w - Complex.I * ↑x := by
    apply Complex.ext <;> simp
    ring
  rw [profile_upper _ _ him, he]

private theorem profile_minus (ρ A x : ℝ) {b : ℝ} (hb : 0 < b) {w : ℂ} (hw : 0 < w.re) :
    profile ρ A (↑x - Complex.I * ↑b * w) =
      (((↑b * star w - Complex.I * ↑x) ^ (ρ : ℂ)) * (A : ℂ)).re := by
  have he : star (↑x - Complex.I * ↑b * w) = ↑x + Complex.I * ↑b * star w := by
    simp
  rw [← profile_conj, he, profile_plus ρ A x hb (w := star w) (by simpa using hw)]

private theorem gap_continuous (bs : List ℝ) {W : ℂ → ℝ} (hW : Continuous W) (x : ℝ) :
    Continuous (profileGap bs W x) := by
  unfold profileGap
  refine Continuous.sub ?_ (continuous_const.mul ?_)
  · apply continuous_list_sum
    intro b _
    exact (hW.comp (by fun_prop)).add (hW.comp (by fun_prop))
  · apply continuous_list_sum
    intro b _
    exact hW.comp (by fun_prop)

private theorem gap_neg (bs : List ℝ) (W : ℂ → ℝ) (x : ℝ) (w : ℂ) :
    profileGap bs W x (-w) = profileGap bs W x w := by
  unfold profileGap
  rw [norm_neg]
  congr 2
  apply List.map_congr_left
  intro b _
  rw [mul_neg, ← sub_eq_add_neg, sub_neg_eq_add, add_comm]

/-- Transfer the two-sided circle inequality, including the purely imaginary
parameter where the original logarithms can have singularities. The limiting
profile itself is continuous, so the last passage uses only finite values. -/
theorem profile_circle {bs : List ℝ} {ρ A : ℝ} (hb : Admissible bs) (hρ : 0 < ρ)
    (h : Inequalities bs (fun w => w ^ (ρ : ℂ) * (A : ℂ)) 1)
    (x : ℝ) (w : ℂ) : profileGap bs (profile ρ A) x w ≤ 0 := by
  have hpos (u : ℂ) (hu : 0 < u.re) : profileGap bs (profile ρ A) x u ≤ 0 := by
    have hu' : 0 < (‖u‖ : ℂ).re := hu.trans_le (Complex.re_le_norm _)
    unfold profileGap
    apply sub_nonpos.mpr
    refine le_trans (le_of_eq ?_) ((h.circle x u hu).trans_eq ?_)
    · apply congrArg List.sum
      apply List.map_congr_left
      intro b hmem
      rw [profile_plus ρ A x (hb.2 b hmem) hu, profile_minus ρ A x (hb.2 b hmem) hu]
    · congr 2
      apply List.map_congr_left
      intro b hmem
      exact (profile_plus ρ A x (hb.2 b hmem) hu').symm
  rcases lt_or_ge w.re 0 with hw | hw
  · rw [← gap_neg]
    exact hpos _ (by simpa using hw)
  · have ht : Tendsto (fun t : ℝ => w + (t : ℂ)) (𝓝[>] 0) (𝓝 w) := by
      have hc : Continuous (fun t : ℝ => w + (t : ℂ)) := by fun_prop
      simpa using (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
    refine le_of_tendsto ((gap_continuous bs (profile_continuous hρ A) x).continuousAt.tendsto.comp ht) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact hpos _ (by simpa using add_pos_of_nonneg_of_pos hw (show 0 < t from ht'))

end
end NeonLean.L3
