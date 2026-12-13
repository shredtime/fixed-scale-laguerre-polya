module

public import NeonLean.Statement
public import NeonLean.AlgebraChecks

@[expose] public section

/-!
# Algebraic rigidity and lifting in V5 §§6 and 8

These proofs treat finite, real-valued profiles. The manuscript's unbounded
logarithms are not replaced by real functions at zeros. The construction of
the homogeneous profile and the analytic estimates in lifting are separate
obligations.
-/

namespace NeonLean

noncomputable section

open Filter Topology

/-- Integer moments of the scales, with the multiplicities in the list. -/
def scaleMoment (bs : List ℝ) (n : ℕ) : ℝ := (bs.map (fun b => b ^ n)).sum

theorem scaleMoment_pos {bs : List ℝ} (h : Admissible bs) (n : ℕ) : 0 < scaleMoment bs n := by
  cases bs with
  | nil => exact False.elim (h.1 rfl)
  | cons b bs =>
    rw [scaleMoment, List.map_cons, List.sum_cons]
    refine add_pos_of_pos_of_nonneg (pow_pos (h.2 b (by simp)) n) (List.sum_nonneg ?_)
    intro a ha
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    exact pow_nonneg (h.2 c (List.mem_cons_of_mem b hc)).le n

/-- Equation (2.4), left side minus right side, for a finite limiting profile W. -/
def profileGap (bs : List ℝ) (W : ℂ → ℝ) (x : ℝ) (w : ℂ) : ℝ :=
  (bs.map (fun b : ℝ =>
    W ((x : ℂ) + Complex.I * (b : ℂ) * w) + W ((x : ℂ) - Complex.I * (b : ℂ) * w))).sum -
    2 * (bs.map (fun b : ℝ => W ((x : ℂ) + Complex.I * (b : ℂ) * (‖w‖ : ℂ)))).sum

/-- The fourth power is inside the real part. -/
def quarticProfile (A : ℝ) (z : ℂ) : ℝ := A * (z ^ 4).re

theorem quartic_vertical_real_part (x b : ℝ) :
    (((x : ℂ) + Complex.I * (b : ℂ)) ^ 4).re = x ^ 4 - 6 * x ^ 2 * b ^ 2 + b ^ 4 := by
  simp [pow_succ, Complex.mul_re, Complex.mul_im]
  ring

theorem quartic_pair_discrepancy (A x b : ℝ) :
    quarticProfile A ((x : ℂ) + Complex.I * (b : ℂ) * Complex.I) +
    quarticProfile A ((x : ℂ) - Complex.I * (b : ℂ) * Complex.I) -
    2 * quarticProfile A ((x : ℂ) + Complex.I * (b : ℂ)) = 24 * A * x ^ 2 * b ^ 2 := by
  have hb : Complex.I * (b : ℂ) * Complex.I = -(b : ℂ) := by
    rw [mul_right_comm, Complex.I_mul_I, neg_one_mul]
  unfold quarticProfile
  rw [hb, ← sub_eq_add_neg, sub_neg_eq_add, ← Complex.ofReal_sub, ← Complex.ofReal_add,
    ← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re,
    quartic_vertical_real_part]
  linear_combination A * quartic_endpoint_identity x b

theorem quartic_profile_discrepancy (bs : List ℝ) (A x : ℝ) :
    profileGap bs (quarticProfile A) x Complex.I = 24 * A * x ^ 2 * scaleMoment bs 2 := by
  unfold profileGap scaleMoment
  simp only [Complex.norm_I, Complex.ofReal_one, mul_one]
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons]
    linear_combination ih + quartic_pair_discrepancy A x b

theorem quartic_profile_gap_pos {bs : List ℝ} (h : Admissible bs)
    {A x : ℝ} (hA : 0 < A) (hx : x ≠ 0) :
    0 < profileGap bs (quarticProfile A) x Complex.I := by
  rw [quartic_profile_discrepancy]
  exact mul_pos (mul_pos (mul_pos (by norm_num) hA) (sq_pos_of_ne_zero hx)) (scaleMoment_pos h 2)

/-- Conditional on having extended (2.4) to the imaginary axis, a positive
quartic profile is impossible. This does not establish that extension. -/
theorem quartic_profile_excluded {bs : List ℝ} (h : Admissible bs) {A : ℝ} (hA : 0 < A) :
    ¬ ∀ (x : ℝ) (w : ℂ), profileGap bs (quarticProfile A) x w ≤ 0 := by
  intro hgap
  exact (quartic_profile_gap_pos h hA one_ne_zero).not_ge (hgap 1 Complex.I)

/-- The real part of the cubic contribution to Hₓ(y) minus Hₓ(0), with repetitions. -/
theorem cubic_vertical_change (bs : List ℝ) (c x y : ℝ) :
    (bs.map (fun b : ℝ => c *
      ((((x : ℂ) + Complex.I * (b : ℂ) * (y : ℂ)) ^ 3 +
        ((x : ℂ) - Complex.I * (b : ℂ) * (y : ℂ)) ^ 3).re - 2 * x ^ 3))).sum =
      -6 * c * x * scaleMoment bs 2 * y ^ 2 := by
  unfold scaleMoment
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, cubic_vertical_real_part]
    ring

/-- One-sided error control suffices. The error may be any upper bound for
the logarithmic difference in §8, provided its ratio to y² tends to zero. -/
theorem cubic_sign_of_error {bs : List ℝ} (h : Admissible bs)
    {α c x : ℝ} {e : ℝ → ℝ} (he : Tendsto (fun y => e y / y ^ 2) atTop (𝓝 0))
    (hi : ∀ᶠ y in atTop, 0 ≤ (2 * α - 6 * c * x) * scaleMoment bs 2 * y ^ 2 + e y) :
    0 ≤ 2 * α - 6 * c * x := by
  let a := (2 * α - 6 * c * x) * scaleMoment bs 2
  have ht : Tendsto (fun y => a + e y / y ^ 2) atTop (𝓝 a) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := a)).add he
  apply nonneg_of_mul_nonneg_left _ (scaleMoment_pos h 2)
  apply ge_of_tendsto ht
  filter_upwards [hi, eventually_gt_atTop (0 : ℝ)] with y hy hypos
  have hsq : 0 < y ^ 2 := pow_pos hypos 2
  have hdiv := div_nonneg hy hsq.le
  rw [add_div, mul_div_cancel_right₀ _ hsq.ne'] at hdiv
  exact hdiv

/-- V5 only needs centers with φ(x) ≠ 0. It is enough for them to be unbounded
in both directions, and no sign hypothesis on α is needed for this step. -/
theorem cubic_sign_elimination {centers : Set ℝ} {α c : ℝ}
    (hlo : ¬ BddBelow centers) (hhi : ¬ BddAbove centers)
    (h : ∀ x ∈ centers, 0 ≤ 2 * α - 6 * c * x) : c = 0 := by
  rcases lt_trichotomy c 0 with hc | hc | hc
  · obtain ⟨x, hx, ht⟩ := not_bddBelow_iff.mp hlo (2 * α / (6 * c))
    have hlt := (lt_div_iff_of_neg (by linarith : 6 * c < 0)).mp ht
    linarith only [hlt, h x hx]
  · exact hc
  · obtain ⟨x, hx, ht⟩ := not_bddAbove_iff.mp hhi (2 * α / (6 * c))
    have hgt := (div_lt_iff₀ (by linarith : 0 < 6 * c)).mp ht
    linarith only [hgt, h x hx]

theorem cubic_sign_elimination_all {α c : ℝ} (h : ∀ x : ℝ, 0 ≤ 2 * α - 6 * c * x) : c = 0 :=
  cubic_sign_elimination (centers := Set.univ) not_bddBelow_univ not_bddAbove_univ
    (fun x _ => h x)

end
end NeonLean
