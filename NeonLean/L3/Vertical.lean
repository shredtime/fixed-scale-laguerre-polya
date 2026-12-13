module

public import NeonLean.L3.Tests

@[expose] public section

/-! Boundary sign for the explicit angular profile. Only the positive-height
inequality is needed. No derivative of a limit of logarithms is interchanged
with that limit. -/
namespace NeonLean.L3

open Complex Real Filter

private theorem axis_cpow_re (ρ : ℝ) :
    ((-I) ^ ((ρ : ℂ) - 1)).re = Real.sin (ρ * π / 2) := by
  rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr I_ne_zero), Complex.exp_re,
    Complex.log_neg_I]
  have him : ((-(π / 2 : ℂ) * I) * ((ρ : ℂ) - 1)).im = π / 2 - ρ * π / 2 := by
    simp [Complex.mul_im]
    ring
  rw [him, Real.cos_pi_div_two_sub]
  simp [Complex.mul_re]

/-- The normal derivative from the open half-plane at horizontal coordinate one. -/
theorem vertical_deriv (bs : List ℝ) (ρ A : ℝ) :
    HasDerivAt (fun y : ℝ => (bs.map (fun b : ℝ =>
      (((↑b * ↑y - I) ^ (ρ : ℂ)) * (A : ℂ)).re)).sum)
      (Real.sin (ρ * π / 2) * (A * ρ * scaleMoment bs 1)) 0 := by
  induction bs with
  | nil => simpa [scaleMoment] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | cons b bs ih =>
    have ha := ((hasDerivAt_id' ((0 : ℝ) : ℂ)).const_mul (b : ℂ)).sub_const I
    have hc := (ha.cpow_const (c := (ρ : ℂ)) (by simp [Complex.mem_slitPlane_iff])).mul_const
      (A : ℂ)
    have ht := hc.real_of_complex
    simp only [Complex.ofReal_zero, mul_zero, zero_sub, mul_one, Complex.re_mul_ofReal,
      Complex.re_ofReal_mul, axis_cpow_re] at ht
    simp only [List.map_cons, List.sum_cons]
    convert ht.add ih using 1
    · funext y
      simp only [Pi.add_apply, Complex.re_mul_ofReal]
    simp only [scaleMoment, List.map_cons, List.sum_cons, pow_one]
    ring

/-- A necessary boundary sign derived before imposing any upper bound on the
order. The original tests only compare two strictly positive heights. -/
theorem boundary_sign {bs : List ℝ} {ρ A : ℝ} (hb : Admissible bs)
    (hr : 0 < ρ) (hA : 0 < A)
    (h : Inequalities bs (fun w => w ^ (ρ : ℂ) * (A : ℂ)) 1) :
    0 ≤ Real.sin (ρ * π / 2) := by
  have ha : AccPt (0 : ℝ) (𝓟 (Set.Ioi 0)) := by
    rw [accPt_principal_iff_nhdsWithin, Set.sdiff_singleton_eq_self (by simp)]
    infer_instance
  apply nonneg_of_mul_nonneg_left _ (mul_pos (mul_pos hA hr) (scaleMoment_pos hb 1))
  apply (vertical_deriv bs ρ A).hasDerivWithinAt.nonneg_of_monotoneOn ha
  intro y hy t _ hyt
  simpa only [Complex.ofReal_one, mul_one] using h.vertical 1 y t hy hyt

/-- Exclusion of all orders strictly between two and four. -/
theorem exclude_low {bs : List ℝ} {ρ A : ℝ} (hb : Admissible bs)
    (h2 : 2 < ρ) (h4 : ρ < 4) (hA : 0 < A)
    (h : Inequalities bs (fun w => w ^ (ρ : ℂ) * (A : ℂ)) 1) : False := by
  have hs := boundary_sign hb (by linarith : 0 < ρ) hA h
  rw [← Real.sin_sub_two_pi] at hs
  exact (Real.sin_neg_of_neg_of_neg_pi_lt
    (by linarith only [mul_lt_mul_of_pos_right h4 Real.pi_pos] : ρ * π / 2 - 2 * π < 0)
    (by linarith only [mul_lt_mul_of_pos_right h2 Real.pi_pos])).not_ge hs

end NeonLean.L3
