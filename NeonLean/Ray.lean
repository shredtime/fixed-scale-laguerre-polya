module

public import NeonLean.Coefficients

@[expose] public section

/-! V5 (2.2). Comparison at arbitrary radii gives both circle domination
and monotonicity. This works even when the constant coefficient vanishes. -/
namespace NeonLean
open scoped ComplexOrder Topology
open Filter

theorem PositiveJet.disk {g : ℂ → ℂ} (hg : PositiveJet g)
    (dg : Differentiable ℂ g) (z : ℂ) (R : ℝ) (hz : ‖z‖ ≤ R) :
    ‖g z‖ ≤ (g R).re := by
  apply (Complex.hasSum_taylorSeries_of_entire dg 0 z).norm_le_of_bounded
    (Complex.hasSum_re (Complex.hasSum_taylorSeries_of_entire dg 0 (R : ℂ)))
  intro n
  have hd := hg n
  have hn : 0 ≤ (iteratedDeriv n g 0).re := (Complex.nonneg_iff.mp hd).1
  have hi : 0 ≤ (n.factorial : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  simp only [sub_zero, smul_eq_mul, norm_mul, norm_pow, Complex.norm_of_nonneg hi,
    ← Complex.re_eq_norm.mpr hd, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz n) hn) hi

theorem PositiveJet.monotone_ray {g : ℂ → ℂ} (hg : PositiveJet g)
    (dg : Differentiable ℂ g) : MonotoneOn (fun y : ℝ => (g y).re) (Set.Ici 0) := by
  intro a ha b _ hab
  exact (Complex.re_le_norm _).trans
    (hg.disk dg a b (by rw [Complex.norm_of_nonneg ha]; exact hab))

theorem PositiveJet.nonzero_ray {g : ℂ → ℂ} (hg : PositiveJet g)
    (dg : Differentiable ℂ g) (ng : g ≠ 0) {y : ℝ} (hy : 0 < y) : g y ≠ 0 := by
  intro he
  apply ng
  apply (Complex.analyticOnNhd_univ_iff_differentiable.mpr dg).eq_of_eventuallyEq
    (g := 0) (z₀ := 0) analyticOnNhd_const
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hy] with w hw
  have hw' : ‖w‖ < y := by simpa [Metric.mem_ball] using hw
  have h := hg.disk dg w y hw'.le
  rw [he, Complex.zero_re] at h
  exact norm_le_zero_iff.mp h

end NeonLean
