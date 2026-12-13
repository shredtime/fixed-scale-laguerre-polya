module

public import NeonLean.L3.Profile

@[expose] public section

/-! Match the complex-power profile at the endpoint to the quartic identity
in the algebraic baseline. The test at the imaginary direction uses continuity
of the limiting profile across the entire real axis. -/
namespace NeonLean.L3

theorem profile_four (A : ℝ) : profile 4 A = quarticProfile A := by
  have even4 : Even (4 : ℕ) := by decide
  have hI : (-Complex.I) ^ (4 : ℕ) = 1 := by
    rw [even4.neg_pow, Complex.I_pow_four]
  have hup (w : ℂ) (hw : 0 ≤ w.im) : profile 4 A w = quarticProfile A w := by
    rw [profile_upper 4 A hw, show ((4 : ℝ) : ℂ) = ((4 : ℕ) : ℂ) by norm_num,
      Complex.cpow_natCast, mul_pow, hI, one_mul, Complex.re_mul_ofReal, mul_comm]
    rfl
  funext z
  rcases le_total 0 z.im with hz | hz
  · exact hup z hz
  · rw [← profile_even 4 A z, hup (-z) (by simpa using hz)]
    simp only [quarticProfile, even4.neg_pow]

theorem exclude_four {bs : List ℝ} {A : ℝ} (hb : Admissible bs) (hA : 0 < A)
    (h : Inequalities bs (fun w => w ^ ((4 : ℝ) : ℂ) * (A : ℂ)) 1) : False := by
  apply quartic_profile_excluded hb hA
  rw [← profile_four]
  exact profile_circle hb (by norm_num) h

end NeonLean.L3
