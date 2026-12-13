module

public import Mathlib

@[expose] public section

/-! A single rotation at orders above four. Its zeroth-order discrepancy
vanishes for each scale, and the second-order terms have strict sign. -/
namespace NeonLean.L3

open scoped Real ComplexConjugate

theorem high_angle {ρ : ℝ} (h : 4 < ρ) :
    ∃ w : ℂ, 0 < w.re ∧ ‖w‖ = 1 ∧ ∀ b : ℝ, 0 < b →
      ((↑b * w) ^ (ρ : ℂ)).re + ((↑b * star w) ^ (ρ : ℂ)).re =
        2 * ((b : ℂ) ^ (ρ : ℂ)).re ∧
      ((↑b * w) ^ ((ρ : ℂ) - 2)).re + ((↑b * star w) ^ ((ρ : ℂ) - 2)).re <
        2 * ((b : ℂ) ^ ((ρ : ℂ) - 2)).re := by
  have hr : 0 < ρ := by linarith
  let θ := 2 * π / ρ
  have hθ : 0 < θ := div_pos Real.two_pi_pos hr
  have hlt : θ < π / 2 := by
    apply (div_lt_iff₀ hr).mpr
    nlinarith [Real.pi_pos]
  have hθρ : θ * ρ = 2 * π := div_mul_cancel₀ _ hr.ne'
  let w := Complex.exp ((θ : ℂ) * Complex.I)
  have hnorm : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have harg : w.arg = θ := by
    have hi : ((θ : ℂ) * Complex.I).im = θ := by simp
    unfold w
    rw [← Complex.log_im, Complex.log_exp _ _, hi] <;> rw [hi] <;> linarith
  have hstar : (star w).arg = -θ := by
    rw [show star w = conj w from rfl, Complex.arg_conj, harg, ite_eq_right (by linarith : θ ≠ π)]
  refine ⟨w, ?_, hnorm, ?_⟩
  · unfold w
    rw [Complex.exp_ofReal_mul_I_re]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
  intro b hb
  have hrot (t : ℝ) :
      ((↑b * w) ^ (t : ℂ)).re + ((↑b * star w) ^ (t : ℂ)).re =
        2 * b ^ t * Real.cos (θ * t) := by
    rw [Complex.cpow_ofReal_re, Complex.cpow_ofReal_re,
      Complex.arg_real_mul _ hb, Complex.arg_real_mul _ hb, harg, hstar,
      norm_mul, norm_mul, norm_star, hnorm, Complex.norm_real, Real.norm_of_nonneg hb.le,
      neg_mul, Real.cos_neg, mul_one, ← two_mul, mul_assoc]
  constructor
  · rw [hrot, hθρ, Real.cos_two_pi, mul_one, ← Complex.ofReal_cpow hb.le, Complex.ofReal_re]
  · have hcos : Real.cos (θ * (ρ - 2)) < 1 := by
      rw [show θ * (ρ - 2) = 2 * π - 2 * θ by linarith only [hθρ], Real.cos_two_pi_sub]
      simpa only [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi
        (le_refl (0 : ℝ)) (show 2 * θ ≤ π by linarith) (by positivity)
    rw [show (ρ : ℂ) - 2 = ((ρ - 2 : ℝ) : ℂ) by push_cast; rfl, hrot,
      ← Complex.ofReal_cpow hb.le, Complex.ofReal_re]
    exact mul_lt_of_lt_one_right (by positivity) hcos

end NeonLean.L3
