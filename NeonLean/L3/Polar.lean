module

public import NeonLean.L3.Profile

@[expose] public section

/-! Polar representation on the closed upper half-plane, including both
ends of the angular interval. -/
namespace NeonLean.L3
noncomputable section

/-- Rotation to the right keeps the logarithm on its principal branch. -/
theorem profile_polar_unit (ρ A : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (hp : θ ≤ Real.pi) :
    profile ρ A (Complex.exp (↑θ * Complex.I)) =
      A * Real.cos (ρ * (θ - Real.pi / 2)) := by
  have him : 0 ≤ (Complex.exp (↑θ * Complex.I)).im := by
    rw [Complex.exp_ofReal_mul_I_im]
    exact Real.sin_nonneg_of_nonneg_of_le_pi hθ hp
  have he : -Complex.I * Complex.exp (↑θ * Complex.I) =
      Complex.exp (↑(θ - Real.pi / 2) * Complex.I) := by
    rw [← Complex.exp_neg_pi_div_two_mul_I, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hlog : Complex.log (Complex.exp (↑(θ - Real.pi / 2) * Complex.I)) =
      ↑(θ - Real.pi / 2) * Complex.I := by
    apply Complex.log_exp <;> simp <;> linarith [Real.pi_pos]
  have hm : ↑(θ - Real.pi / 2) * Complex.I * (ρ : ℂ) =
      ↑(ρ * (θ - Real.pi / 2)) * Complex.I := by rw [Complex.ofReal_mul]; ring
  rw [profile_upper _ _ him, he, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), hlog,
    hm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.exp_ofReal_mul_I_re, mul_comm]

/-- Explicit angular representation for every positive radius. -/
theorem profile_polar (ρ A : ℝ) {r θ : ℝ} (hr : 0 < r) (hθ : 0 ≤ θ) (hp : θ ≤ Real.pi) :
    profile ρ A (↑r * Complex.exp (↑θ * Complex.I)) =
      A * r ^ ρ * Real.cos (ρ * (θ - Real.pi / 2)) := by
  rw [profile_homogeneous _ _ hr, profile_polar_unit _ _ hθ hp]
  ring

/-- The boundary traces from the two half-planes agree. -/
theorem profile_real (ρ A : ℝ) {x : ℝ} (hx : x ≠ 0) :
    profile ρ A x = A * |x| ^ ρ * Real.cos (ρ * Real.pi / 2) := by
  have he : profile ρ A x = profile ρ A (↑|x|) := by
    rcases lt_or_gt_of_ne hx with hn | hp
    · rw [abs_of_neg hn, Complex.ofReal_neg, profile_even ρ A _]
    · rw [abs_of_pos hp]
  have hu := profile_polar ρ A (abs_pos.mpr hx) (θ := 0) le_rfl Real.pi_pos.le
  rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
    show ρ * (0 - Real.pi / 2) = -(ρ * Real.pi / 2) by ring, Real.cos_neg] at hu
  exact he.trans hu

end
end NeonLean.L3
