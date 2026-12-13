module

public import NeonLean.L3.Polar

@[expose] public section

/-! The exact circular mean at the origin. This point is left out of the
nonzero-axis argument, which uses a local branch of the complex power. -/
namespace NeonLean.L3
open Filter MeasureTheory
open scoped Real Topology

/-- The sign of the circular mean at the origin is precisely the sign of the
normal derivative on the positive real axis when the amplitude is positive. -/
theorem profile_origin_mean {ρ : ℝ} (hρ : 0 < ρ) (A : ℝ) {r : ℝ} (hr : 0 < r) :
    Real.circleAverage (profile ρ A) 0 r =
      2 * r ^ ρ * A * Real.sin (ρ * π / 2) / (π * ρ) := by
  let g (θ : ℝ) := profile ρ A (circleMap 0 r θ)
  have hc : Continuous g := (profile_continuous hρ A).comp (continuous_circleMap _ _)
  have hp (θ : ℝ) : g (θ + π) = g θ := by
    unfold g
    rw [circleMap_zero, Complex.ofReal_add, add_mul, Complex.exp_add_pi_mul_I, mul_neg,
      profile_even, circleMap_zero]
  have hshift : (∫ θ in π..2 * π, g θ) = ∫ θ in 0..π, g θ := by
    have hi := intervalIntegral.integral_comp_add_right (a := 0) (b := π) g π
    simpa only [hp, zero_add, ← two_mul] using hi.symm
  have hsum : (∫ θ in 0..2 * π, g θ) = 2 * ∫ θ in 0..π, g θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 π) (hc.intervalIntegrable π (2 * π)), hshift, two_mul]
  have hi : (∫ θ in 0..π, g θ) =
      ∫ θ in 0..π, r ^ ρ * A * Real.cos (ρ * θ + -(ρ * π / 2)) := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    unfold g
    rw [circleMap_zero, profile_polar ρ A hr hθ.1 hθ.2, mul_comm A,
      show ρ * (θ - π / 2) = ρ * θ + -(ρ * π / 2) by ring]
  rw [Real.circleAverage_def, smul_eq_mul, hsum, hi, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_add Real.cos hρ.ne', smul_eq_mul, integral_cos,
    mul_zero, zero_add, show ρ * π + -(ρ * π / 2) = ρ * π / 2 by ring, Real.sin_neg]
  ring

theorem profile_origin {ρ A : ℝ} (hρ : 0 < ρ) (hA : 0 < A)
    (hs : 0 ≤ Real.sin (ρ * π / 2)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, profile ρ A 0 ≤ Real.circleAverage (profile ρ A) 0 r := by
  have hz : profile ρ A 0 = 0 := by
    simp [profile, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hρ.ne')]
  filter_upwards [self_mem_nhdsWithin] with r h
  have hpos : 0 < r := h
  rw [hz, profile_origin_mean hρ A hpos]
  positivity

end NeonLean.L3
