module

public import Mathlib

@[expose] public section

/-!
## The scalar iteration in V5 §3 and its use in §4

This module starts at (3.4). Deriving (3.4) from the analytic estimates for the
symmetrized function is a separate, open obligation. No bound on the order of
the original input is a hypothesis here.
-/

namespace NeonLean
open Filter
open scoped Topology

/-- The hypotheses for the iteration at the end of Lemma 3. In particular, the
last field ranges over every real radius at least one. -/
structure RadiusRecurrence (M : ℝ → ℝ) (K κ : ℝ) : Prop where
  mono : MonotoneOn M (Set.Ioi 0)
  one_lt_K : 1 < K
  kappa_pos : 0 < κ
  kappa_lt_one : κ < 1
  step : ∀ s : ℝ, 1 ≤ s → M s ≤ K * M (κ * s)

namespace RadiusRecurrence
variable {M : ℝ → ℝ} {K κ : ℝ}

/-- Monotonicity and the step at one already force this weak sign. -/
theorem nonneg_one (h : RadiusRecurrence M K κ) : 0 ≤ M 1 := by
  have hm : M κ ≤ M 1 := h.mono h.kappa_pos zero_lt_one h.kappa_lt_one.le
  have hk := h.one_lt_K
  have hs := h.step 1 le_rfl
  rw [mul_one] at hs
  by_contra! hneg
  have hl := mul_lt_mul_of_neg_right hk (lt_of_le_of_lt hm hneg)
  linarith

/-- Iterate outwards from a radius at least one. Each use of the recurrence
contracts from a radius at least one, even when the starting radius equals one. -/
theorem iterate (h : RadiusRecurrence M K κ) (n : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    M ((κ⁻¹) ^ n * s) ≤ K ^ n * M s := by
  have hq : 1 < κ⁻¹ := (one_lt_inv₀ h.kappa_pos).mpr h.kappa_lt_one
  induction n with
  | zero => simp
  | succ n ih =>
    have hrad : 1 ≤ κ⁻¹ ^ (n + 1) * s := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hq.le) hs
    have he : κ * (κ⁻¹ ^ (n + 1) * s) = κ⁻¹ ^ n * s := by
      rw [pow_succ', mul_assoc, ← mul_assoc κ, mul_inv_cancel₀ h.kappa_pos.ne', one_mul]
    calc
      _ ≤ K * M (κ * (κ⁻¹ ^ (n + 1) * s)) := h.step _ hrad
      _ = K * M (κ⁻¹ ^ n * s) := by rw [he]
      _ ≤ K * (K ^ n * M s) :=
        mul_le_mul_of_nonneg_left ih (zero_le_one.trans h.one_lt_K.le)
      _ = _ := by rw [← mul_assoc, ← pow_succ']

/-- A single constant works for every radius in §4, for each fixed dilation. -/
theorem dilation (h : RadiusRecurrence M K κ) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 ≤ s → M (A * s) ≤ C * M s := by
  have hq : 1 < κ⁻¹ := (one_lt_inv₀ h.kappa_pos).mpr h.kappa_lt_one
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt A hq
  refine ⟨K ^ n, pow_pos (zero_lt_one.trans h.one_lt_K) _, ?_⟩
  intro s hs
  have hs' := zero_lt_one.trans_le hs
  exact le_trans (h.mono (mul_pos hA hs') (mul_pos (hA.trans hn) hs')
    (mul_le_mul_of_nonneg_right hn.le hs'.le)) (h.iterate n hs)

/-- The explicit real exponent in the last display of the proof of Lemma 3.
Use a geometric interval containing s, avoiding any rounding conventions. -/
theorem power_bound (h : RadiusRecurrence M K κ) {s : ℝ} (hs : 1 ≤ s) :
    M s ≤ K * M 1 * s ^ (Real.log K / Real.log κ⁻¹) := by
  have hq : 1 < κ⁻¹ := (one_lt_inv₀ h.kappa_pos).mpr h.kappa_lt_one
  have hq' := zero_lt_one.trans hq
  have hk := zero_lt_one.trans h.one_lt_K
  have hl := Real.log_pos hq
  let α := Real.log K / Real.log κ⁻¹
  have ha : 0 < α := div_pos (Real.log_pos h.one_lt_K) hl
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hs hq
  have hpow : K ^ n ≤ s ^ α := by
    have he : (κ⁻¹) ^ α = K := by
      rw [Real.rpow_def_of_pos hq', mul_div_cancel₀ _ hl.ne', Real.exp_log hk]
    calc
      _ = ((κ⁻¹) ^ α) ^ n := by rw [he]
      _ = (κ⁻¹ ^ n) ^ α := by
        rw [← Real.rpow_mul_natCast hq'.le, mul_comm α, Real.rpow_natCast_mul hq'.le]
      _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hq'.le _) hn ha.le
  calc
    _ ≤ M (κ⁻¹ ^ (n + 1)) := h.mono (zero_lt_one.trans_le hs)
      (pow_pos hq' _) hn'.le
    _ ≤ K ^ (n + 1) * M 1 := by simpa only [mul_one] using h.iterate (n + 1) (le_refl 1)
    _ = K * M 1 * K ^ n := by
      rw [pow_succ]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (mul_nonneg hk.le h.nonneg_one)

/-- A polynomial upper bound with positive constant even in the zero case. -/
theorem polynomial_bound (h : RadiusRecurrence M K κ) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ s : ℝ, 1 ≤ s → M s ≤ C * s ^ N := by
  have hk := zero_lt_one.trans h.one_lt_K
  have hc := mul_nonneg hk.le h.nonneg_one
  obtain ⟨N, hN⟩ := exists_nat_ge (Real.log K / Real.log κ⁻¹)
  refine ⟨K * M 1 + 1, N, by linarith, ?_⟩
  intro s hs
  have hpow := Real.rpow_le_rpow_of_exponent_le hs hN
  rw [Real.rpow_natCast] at hpow
  exact (h.power_bound hs).trans (mul_le_mul (by linarith) hpow
    (Real.rpow_nonneg (zero_le_one.trans hs) _) (by linarith))

/-- In the nonconstant branch of V5, M(1) is strictly positive. The limsup
is taken in the extended reals to make the assertion of finiteness substantive.
Only radii s > 1 are used in the logarithmic comparisons, where M(s) > 0. -/
theorem log_order_bounds (h : RadiusRecurrence M K κ) (hpos : 0 < M 1) :
    let ρ := limsup (fun s : ℝ => ((Real.log (M s) / Real.log s : ℝ) : EReal)) atTop
    0 ≤ ρ ∧ ρ ≤ ((Real.log K / Real.log κ⁻¹ : ℝ) : EReal) := by
  have hk := zero_lt_one.trans h.one_lt_K
  let α := Real.log K / Real.log κ⁻¹
  have h₁ : Tendsto (fun s : ℝ => Real.log (M 1) / Real.log s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h₂ : Tendsto (fun s : ℝ => Real.log (K * M 1) / Real.log s + α) atTop (𝓝 α) := by
    have ht : Tendsto (fun s : ℝ => Real.log (K * M 1) / Real.log s) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    simpa only [zero_add] using ht.add_const α
  dsimp only
  constructor
  · rw [← EReal.coe_zero, ← (EReal.tendsto_coe.mpr h₁).limsup_eq]
    refine limsup_le_limsup ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
    exact EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right
      (Real.log_le_log hpos (h.mono zero_lt_one (zero_lt_one.trans hs) hs.le))
      (Real.log_pos hs).le)
  · change _ ≤ (α : EReal)
    rw [← (EReal.tendsto_coe.mpr h₂).limsup_eq]
    refine limsup_le_limsup ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
    have hs' := zero_lt_one.trans hs
    have hm : 0 < M s := hpos.trans_le (h.mono zero_lt_one hs' hs.le)
    have hls := Real.log_pos hs
    apply EReal.coe_le_coe_iff.mpr
    calc
      _ ≤ Real.log (K * M 1 * s ^ α) / Real.log s :=
        div_le_div_of_nonneg_right (Real.log_le_log hm (h.power_bound hs.le)) hls.le
      _ = _ := by
        rw [Real.log_mul (mul_pos hk hpos).ne' (Real.rpow_pos_of_pos hs' α).ne',
          Real.log_rpow hs', add_div, mul_div_cancel_right₀ _ hls.ne']

end RadiusRecurrence
end NeonLean
