module

public import NeonLean.L4.Base

@[expose] public section

/-! Uniform bounds before passing to a normal-family limit. The linear
terms from the signed roots cancel exactly, even when their sum is unbounded. -/
namespace NeonLean.L4
noncomputable section

/-- A global estimate for a single factor. Squaring and using the tangent
line to the exponential avoids taking a logarithm at a zero. -/
theorem linear_factor_bound (v : ℂ) : ‖1 - v‖ ≤ Real.exp (‖v‖ ^ 2 / 2 - v.re) := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
  rw [← Real.exp_nat_mul, Nat.cast_ofNat,
    show (2 : ℝ) * (‖v‖ ^ 2 / 2 - v.re) = ‖v‖ ^ 2 - 2 * v.re by ring]
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  exact le_of_eq (by ring)

/-- The signed linear moment is kept exactly. Only the nonnegative inverse
square sum will need an upper bound. -/
theorem Q_bound (F : Finset ℝ) (m : ℝ → ℕ) (z : ℂ) :
    ‖Q F m z‖ ≤ Real.exp ((∑ t ∈ F, (m t : ℝ) / t ^ 2) * (‖z‖ ^ 2 / 2) -
      (∑ t ∈ F, (m t : ℝ) / t) * z.re) := by
  rw [Q, norm_prod, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun t _ => norm_nonneg _) ?_
  intro t _
  rw [norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) (linear_factor_bound (z / t)) (m t)).trans_eq ?_
  rw [← Real.exp_nat_mul, Complex.div_ofReal_re, norm_div, Complex.norm_real, Real.norm_eq_abs,
    div_pow, sq_abs]
  congr 1
  ring

/-- Uniform disk bounds for the normalized approximants. We bound the
quadratic term in absolute value after combining the two exponentials. -/
theorem Cutoff.approx_bound {f : ℂ → ℂ} (a : Cutoff f) (_h0 : f 0 = 1) (b c : ℝ)
    (hc : ∀ n, a.invSum n 0 ≤ c) (hD : ∀ n, -c ≤ a.D n 0 ∧ a.D n 0 ≤ 0) :
    ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ n, ∀ z : ℂ, ‖z‖ ≤ R →
      ‖Q (a.F n) a.m z * Complex.exp ((↑(b + ∑ t ∈ a.F n, (a.m t : ℝ) / t) : ℂ) * z +
        ↑(a.D n 0 / 2) * z ^ 2)‖ ≤ C := by
  intro R hR
  refine ⟨Real.exp (|b| * R + c * R ^ 2), ?_⟩
  intro n z hz
  have hc' : (∑ t ∈ a.F n, (a.m t : ℝ) / t ^ 2) ≤ c := by
    simpa [Cutoff.invSum] using hc n
  have hcp : 0 ≤ c := by linarith [(hD n).1, (hD n).2]
  have hd : |a.D n 0| ≤ c := abs_le.mpr ⟨(hD n).1, (hD n).2.trans hcp⟩
  have hsq : ‖z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz _
  have hlin : b * z.re ≤ |b| * R := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hz) (abs_nonneg _)
  have hquad : a.D n 0 * (z ^ 2).re ≤ c * R ^ 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    have hre := Complex.abs_re_le_norm (z ^ 2)
    rw [norm_pow] at hre
    exact mul_le_mul hd (hre.trans hsq) (abs_nonneg _) hcp
  have hmain := (mul_le_mul_of_nonneg_right hc' (sq_nonneg ‖z‖)).trans
    (mul_le_mul_of_nonneg_left hsq hcp)
  rw [norm_mul, Complex.norm_exp]
  refine (mul_le_mul_of_nonneg_right (Q_bound _ _ _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp, Complex.add_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]
  linarith only [hlin, hquad, hmain]

end
end NeonLean.L4
