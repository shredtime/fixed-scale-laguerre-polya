module

public import NeonLean.L4.Base

@[expose] public section

/-! Pair a finite signed zero product at an arbitrary eligible center.
The same cutoff works for every center. On the outer circle all the
paired factors have norm at least one, including those for repeated roots. -/
namespace NeonLean.L4.Cutoff
open Metric
noncomputable section

variable {f : ℂ → ℂ} (a : Cutoff f)

private theorem pair_factor {t x : ℂ} (ht : t ≠ 0) (hne : t ≠ x) (z : ℂ) :
    (1 - (z + x) / t) / (1 - x / t) * ((1 - (-z + x) / t) / (1 - x / t)) =
      1 - z ^ 2 / (t - x) ^ 2 := by
  simp only [one_sub_div ht, div_div_div_cancel_right₀ ht]
  have hn := sub_ne_zero.mpr hne
  field_simp
  ring

/-- Exact identity on the entire plane. Only the center denominators
are cancelled, and none of the shifted factors is required to be nonzero. -/
theorem pair_fac (h0 : f 0 = 1) (n : ℕ) (x : ℝ) (hx : f x ≠ 0) (z : ℂ) :
    normalizedPair f x z = normalizedPair (a.K n) x z *
      ∏ t ∈ a.F n, (1 - z ^ 2 / ((t : ℂ) - x) ^ 2) ^ (a.m t) := by
  have he : normalizedPair f x z =
      normalizedPair (a.K n) x z * normalizedPair (Q (a.F n) a.m) x z := by
    unfold normalizedPair
    rw [a.fac n (z + x), a.fac n (-z + x), a.fac n x]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ac_rfl
  rw [he]
  congr 1
  unfold normalizedPair Q
  rw [← Finset.prod_div_distrib, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro t ht
  have hf := ((a.mem n t).mp ht).1
  have ht0 : (t : ℂ) ≠ 0 := fun h => by rw [h, h0] at hf; exact one_ne_zero hf
  have htx : (t : ℂ) ≠ x := fun h => hx (h ▸ hf)
  rw [← div_pow, ← div_pow, ← mul_pow, pair_factor ht0 htx]

/-- On the inner disk the quotient pair is obtained by exponentiating
the centered logarithm. No principal branch is needed. -/
theorem exp_pair (n : ℕ) (x : ℝ) (hr : |x| < rad n / 2)
    (z : ℂ) (hz : z ∈ ball (0 : ℂ) (rad n / 2)) :
    normalizedPair (a.K n) x z = Complex.exp (a.H n x z) := by
  have hx : ‖(x : ℂ)‖ < rad n / 2 := by simpa using hr
  have hsmall : ‖z‖ < rad n / 2 := mem_ball_zero_iff.mp hz
  have hmem : (x : ℂ) ∈ ball (0 : ℂ) (rad n) :=
    mem_ball_zero_iff.mpr (by linarith [norm_nonneg z])
  have hadd : (x : ℂ) + z ∈ ball (0 : ℂ) (rad n) :=
    mem_ball_zero_iff.mpr ((norm_add_le _ _).trans_lt (by linarith))
  have hsub : (x : ℂ) - z ∈ ball (0 : ℂ) (rad n) :=
    mem_ball_zero_iff.mpr ((norm_sub_le _ _).trans_lt (by linarith))
  rw [normalizedPair, H, two_mul, Complex.exp_sub, Complex.exp_add, Complex.exp_add,
    a.exp n _ hmem, a.exp n _ hadd, a.exp n _ hsub, add_comm z, add_comm (-z),
    ← sub_eq_add_neg, div_mul_div_comm]

private theorem factor_large {t x : ℝ} {z : ℂ} (hne : t ≠ x) (hz : 2 * |t - x| ≤ ‖z‖) :
    1 ≤ ‖1 - z ^ 2 / ((t : ℂ) - x) ^ 2‖ := by
  have hb : 2 ≤ ‖z / ((t : ℂ) - x)‖ := by
    rw [norm_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))).mpr hz
  rw [← div_pow, norm_sub_rev]
  refine le_trans ?_ (norm_sub_norm_le _ _)
  rw [norm_pow, norm_one]
  nlinarith

private theorem pair_diff {g : ℂ → ℂ} (hg : Differentiable ℂ g) (x : ℝ) :
    Differentiable ℂ (normalizedPair g x) := by
  unfold normalizedPair
  fun_prop

private theorem pair_zero {g : ℂ → ℂ} {x : ℝ} (hx : g x ≠ 0) : normalizedPair g x 0 = 1 := by
  simp [normalizedPair, div_self hx]

/-- Uniform interior upper bound obtained from the outer circle by the
maximum modulus principle applied to the entire quotient pair. -/
theorem pair_bound (hf : IsRealEntire f) (h0 : f 0 = 1) (n : ℕ) (x : ℝ) (hx : f x ≠ 0)
    (hr : |x| < rad n / 2) (z : ℂ) (hz : z ∈ ball (0 : ℂ) (rad n / 2)) :
    (a.H n x z).re ≤ maxLog (normalizedPair f x) (3 * rad n) := by
  have hp : 0 < 3 * rad n := by unfold rad; positivity
  have hk : a.K n x ≠ 0 := by
    intro hh
    apply hx
    rw [a.fac n, hh, mul_zero]
  have hsmall : ‖z‖ ≤ 3 * rad n := by linarith [mem_ball_zero_iff.mp hz]
  have hm := maxLog_bound (pair_diff (a.entire n) x) (pair_zero hk) hp hsmall
  rw [a.exp_pair n x hr z hz, Complex.norm_exp, Real.log_exp] at hm
  refine hm.trans (maxLog_le_sphere (pair_diff (a.entire n) x) (pair_zero hk) hp ?_)
  intro w hw hn
  refine le_trans (Real.log_le_log (norm_pos_iff.mpr hn) ?_)
    (maxLog_bound (pair_diff hf.1 x) (pair_zero hx) hp hw.le)
  rw [a.pair_fac h0 n x hx w, norm_mul, norm_prod]
  refine le_mul_of_one_le_right (norm_nonneg _) (Finset.one_le_prod₀ ?_)
  intro t ht
  rw [norm_pow]
  obtain ⟨hf', ht'⟩ := (a.mem n _).mp ht
  have hne : t ≠ x := by rintro rfl; exact hx hf'
  apply one_le_pow₀
  apply factor_large hne
  linarith [abs_sub t x]

/-- At an imaginary displacement each finite paired factor is positive.
This real logarithm identity is valid for every sign of the displacement. -/
theorem pair_axis (h0 : f 0 = 1) (n : ℕ) (x : ℝ) (hx : f x ≠ 0)
    (hr : |x| < rad n / 2) (y : ℝ) (hy : |y| < rad n / 2) :
    Real.log ‖normalizedPair f x (Complex.I * y)‖ = (a.H n x (Complex.I * y)).re +
      ∑ t ∈ a.F n, (a.m t : ℝ) * Real.log (1 + y ^ 2 / (t-x) ^ 2) := by
  have hz : Complex.I * (y : ℂ) ∈ ball (0 : ℂ) (rad n / 2) := by
    simpa [mem_ball_zero_iff] using hy
  have he (t : ℝ) : ‖(1 - (Complex.I * (y : ℂ)) ^ 2 / ((t : ℂ) - x) ^ 2) ^ (a.m t)‖ =
      (1 + y ^ 2 / (t-x) ^ 2) ^ (a.m t) := by
    have eq : 1 - (Complex.I * (y : ℂ)) ^ 2 / ((t : ℂ) - x) ^ 2 =
        (↑(1 + y ^ 2 / (t-x) ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [mul_pow, Complex.I_sq, neg_one_mul, neg_div, sub_neg_eq_add]
    rw [norm_pow, eq, Complex.norm_of_nonneg (by positivity)]
  have hn (t : ℝ) (_ : t ∈ a.F n) : (1 + y ^ 2 / (t-x) ^ 2) ^ (a.m t) ≠ 0 := by positivity
  rw [a.pair_fac h0 n x hx, a.exp_pair n x hr _ hz, norm_mul, Complex.norm_exp, norm_prod]
  simp only [he]
  rw [Real.log_mul (Real.exp_pos _).ne' (Finset.prod_ne_zero_iff.mpr hn), Real.log_exp,
    Real.log_prod hn]
  simp only [Real.log_pow]

end
end NeonLean.L4.Cutoff
