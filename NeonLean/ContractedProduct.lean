module

public import NeonLean.MaxModulus

@[expose] public section

/-!
## The product over scales below the normalized maximum

With the largest scale normalized to one, the factors at scale one are
retained to the exact multiplicity `bs.count 1`. Here the variable has
already been rotated, so the lower-scale factors use b z rather than i b w.
The norm inequality is valid on the whole disk. Its logarithmic form is
used only where the two factors on the left are nonzero.
-/

namespace NeonLean

noncomputable def contractedProduct (bs : List ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((bs.filter (· != 1)).map (fun b => f ((b : ℂ) * z))).prod

theorem contractedProduct_cons_one (bs : List ℝ) (f : ℂ → ℂ) :
    contractedProduct (1 :: bs) f = contractedProduct bs f := by
  funext z
  simp [contractedProduct]

theorem contractedProduct_cons_of_ne {b : ℝ} (hb : b ≠ 1) (bs : List ℝ)
    (f : ℂ → ℂ) (z : ℂ) :
    contractedProduct (b :: bs) f z = f ((b : ℂ) * z) * contractedProduct bs f z := by
  simp [contractedProduct, hb]

theorem contractedProduct_differentiable (bs : List ℝ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (contractedProduct bs f) := by
  induction bs with
  | nil => exact differentiable_const _
  | cons b bs ih =>
    by_cases hb : b = 1
    · rw [hb, contractedProduct_cons_one]
      exact ih
    rw [show contractedProduct (b :: bs) f = _ from
      funext (contractedProduct_cons_of_ne hb bs f)]
    exact Differentiable.mul
      (hf.comp (show Differentiable ℂ (fun z : ℂ => (b : ℂ) * z) by fun_prop)) ih

theorem contractedProduct_zero (bs : List ℝ) {f : ℂ → ℂ} (h0 : f 0 = 1) :
    contractedProduct bs f 0 = 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    by_cases hb : b = 1
    · rw [hb, contractedProduct_cons_one, ih]
    rw [contractedProduct_cons_of_ne hb, mul_zero, h0, one_mul, ih]

/-- The coarser factor bs.length allows the same bound for any number of
maximal scales. At a zero the finite representative is zero, and the bound
holds because the normalized maximum is nonnegative. -/
theorem contractedProduct_bound {bs : List ℝ} {f : ℂ → ℂ} {R q : ℝ}
    (hf : Differentiable ℂ f) (h0 : f 0 = 1) (hb : Admissible bs)
    (hgap : ∀ b ∈ bs, b ≠ 1 → b ≤ q) (hq : 0 < q) (hR : 0 < R)
    {z : ℂ} (hz : ‖z‖ ≤ R) :
    Real.log ‖contractedProduct bs f z‖ ≤ (bs.length : ℝ) * maxLog f (q * R) := by
  have hp := hb.2
  clear hb
  have hm := maxLog_nonneg hf h0 (mul_pos hq hR)
  induction bs with
  | nil => simp [contractedProduct]
  | cons b bs ih =>
    have hb := hp b List.mem_cons_self
    specialize ih (fun t ht => hgap t (List.mem_cons_of_mem _ ht))
      (fun t ht => hp t (List.mem_cons_of_mem _ ht))
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    by_cases h : b = 1
    · rw [h, contractedProduct_cons_one]
      linarith
    by_cases hn : contractedProduct (b :: bs) f z = 0
    · rw [hn, norm_zero, Real.log_zero]
      exact mul_nonneg (by positivity) hm
    rw [contractedProduct_cons_of_ne h] at hn ⊢
    obtain ⟨hn₁, hn₂⟩ := mul_ne_zero_iff.mp hn
    have hrad : ‖(b : ℂ) * z‖ ≤ q * R := by
      rw [norm_mul, Complex.norm_of_nonneg hb.le]
      exact mul_le_mul (hgap b List.mem_cons_self h) hz (norm_nonneg _) hq.le
    have hbound := maxLog_bound hf h0 (mul_pos hq hR) hrad
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hn₁) (norm_ne_zero_iff.mpr hn₂)]
    linarith

/-- Evenness makes each pair a square. This is a polynomial identity in
the factor values and so also holds through all their zeros. -/
theorem shiftedProduct_eq_contractedProduct_sq (bs : List ℝ) {f : ℂ → ℂ}
    (he : Function.Even f) (w : ℂ) :
    shiftedProduct bs 0 f 0 w =
      (f (Complex.I * w) ^ bs.count 1 * contractedProduct bs f (Complex.I * w)) ^ 2 := by
  induction bs with
  | nil => simp [shiftedProduct, contractedProduct]
  | cons b bs ih =>
    rw [shiftedProduct_cons, Complex.ofReal_zero, zero_add, zero_sub, he, ih]
    by_cases hb : b = 1
    · rw [hb, Complex.ofReal_one, mul_one, contractedProduct_cons_one, List.count_cons_self,
        pow_succ]
      ring
    rw [contractedProduct_cons_of_ne hb, List.count_cons_of_ne hb,
      show Complex.I * (b : ℂ) * w = (b : ℂ) * (Complex.I * w) by ring]
    ring

/-- Neither factor of the rotated product vanishes on the positive axis.
The first factor is the whole power, including the case of exponent zero. -/
theorem contractedProduct_axis_ne_zero {bs : List ℝ} {f : ℂ → ℂ} {R : ℝ}
    (hf : Differentiable ℂ f) (h0 : f 0 = 1) (ht : TestNonneg bs 0 f)
    (he : Function.Even f) (hR : 0 < R) :
    f (Complex.I * R) ^ bs.count 1 ≠ 0 ∧ contractedProduct bs f (Complex.I * R) ≠ 0 := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_le (ht.axis_norm_ge_one hf h0 hR.le))
  rw [shiftedProduct_eq_contractedProduct_sq bs he, pow_ne_zero_iff (by decide : 2 ≠ 0),
    mul_ne_zero_iff] at hn
  exact hn

/-- Disk comparison before taking logarithms, also at a zero of either factor. -/
theorem contractedProduct_norm_le {bs : List ℝ} {f : ℂ → ℂ} {R : ℝ}
    (hf : Differentiable ℂ f) (ht : TestNonneg bs 0 f) (he : Function.Even f)
    {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖f z ^ bs.count 1 * contractedProduct bs f z‖ ≤
      ‖f (Complex.I * R) ^ bs.count 1 * contractedProduct bs f (Complex.I * R)‖ := by
  have hj := (testNonneg_iff_jet bs 0 f).mp ht 0
  have h := (hj.disk (shiftedProduct_differentiable bs 0 hf 0) (-(Complex.I * z)) R
    (by simpa using hz)).trans (Complex.re_le_norm _)
  rw [shiftedProduct_eq_contractedProduct_sq bs he, shiftedProduct_eq_contractedProduct_sq bs he,
    mul_neg, ← mul_assoc Complex.I, Complex.I_mul_I, neg_one_mul, neg_neg, norm_pow, norm_pow] at h
  exact le_of_sq_le_sq h (norm_nonneg _)

/-- Pointwise mixed comparison. The assumptions on the left are exactly what
is needed here for using the ordinary real logarithm on both input factors. -/
theorem contractedProduct_mixed {bs : List ℝ} {f : ℂ → ℂ} {R : ℝ}
    (hf : IsRealEntire f) (h0 : f 0 = 1) (ht : TestNonneg bs 0 f)
    (he : Function.Even f) (hR : 0 < R) {z : ℂ} (hz : ‖z‖ ≤ R)
    (hp : contractedProduct bs f z ≠ 0) (hnz : f z ≠ 0) :
    (bs.count 1 : ℝ) * Real.log ‖f z‖ + Real.log ‖contractedProduct bs f z‖ ≤
    (bs.count 1 : ℝ) * Real.log ‖f (Complex.I * R)‖ +
      Real.log ‖contractedProduct bs f (Complex.I * R)‖ := by
  have hzpow := pow_ne_zero (bs.count 1) hnz
  obtain ⟨hpow, hprod⟩ := contractedProduct_axis_ne_zero hf.1 h0 ht he hR
  have h := Real.log_le_log (norm_pos_iff.mpr (mul_ne_zero hzpow hp))
    (contractedProduct_norm_le hf.1 ht he hz)
  rw [norm_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hzpow) (norm_ne_zero_iff.mpr hp),
    Real.log_mul (norm_ne_zero_iff.mpr hpow) (norm_ne_zero_iff.mpr hprod),
    norm_pow, norm_pow, Real.log_pow, Real.log_pow] at h
  exact h

end NeonLean
