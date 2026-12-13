module

public import NeonLean.AxisOrder
public import NeonLean.L3.Weights

@[expose] public section

/-! Sampling the actual axis growth on a geometric grid. -/
namespace NeonLean.L3
open Filter

private theorem power_order (a : ℝ) :
    Comparison.logOrder (fun r : ℝ => r ^ a) = (a : EReal) := by
  unfold Comparison.logOrder
  refine (limsup_congr (v := fun _ : ℝ => (a : EReal)) ?_).trans (limsup_const _)
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
  rw [Real.log_rpow (zero_lt_one.trans hr), mul_div_cancel_right₀ _ (Real.log_pos hr).ne']

private theorem grid_power {d c : ℝ} (hd : 1 < d) (hc : 0 < c) (k : ℕ) :
    (d ^ k) ^ Real.logb d c = c ^ k := by
  have hd' := zero_lt_one.trans hd
  rw [← Real.rpow_natCast_mul hd'.le, mul_comm, Real.rpow_mul_natCast hd'.le,
      Real.rpow_logb hd' hd.ne' hc]

/-- A monotone positive function of finite logarithmic order has the same
critical exponent along *every* geometric grid starting at 2. No bound at
the critical exponent itself is assumed or inferred. -/
theorem grid_growth {Φ : ℝ → ℝ} {ρ d : ℝ}
    (hpos : ∀ r : ℝ, 0 < r → 0 < Φ r) (hmono : MonotoneOn Φ (Set.Ici 0))
    (horder : Comparison.logOrder Φ = (ρ : EReal)) (hd : 1 < d) :
    CriticalGrowth (fun k : ℕ => Φ (2 * d ^ k)) (d ^ ρ) := by
  have hd' := zero_lt_one.trans hd
  have hq := Real.rpow_pos_of_pos hd' ρ
  refine ⟨fun k => hpos _ (by positivity), hq, ?_, ?_⟩
  · intro c hqc
    have hc := hq.trans hqc
    let a := Real.logb d c
    have hlt : Comparison.logOrder Φ < (a : EReal) := by
      rw [horder]
      exact EReal.coe_lt_coe_iff.mpr ((Real.lt_logb_iff_rpow_lt hd hc).mpr hqc)
    unfold Comparison.logOrder at hlt
    have hup : ∀ᶠ r : ℝ in atTop, Φ r ≤ r ^ a := by
      filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_lt_of_limsup_lt hlt] with r hr h
      exact ((Real.logb_lt_iff_lt_rpow hr (hpos _ (zero_lt_one.trans hr))).mp
        (EReal.coe_lt_coe_iff.mp h)).le
    have hgrid : Tendsto (fun k : ℕ => 2 * d ^ k) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hd).const_mul_atTop zero_lt_two
    have hb : IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ => Φ (2 * d ^ k) / c ^ k) := by
      apply isBoundedUnder_of_eventually_le (a := (2 : ℝ) ^ a)
      filter_upwards [hgrid.eventually hup] with k hk
      rw [div_le_iff₀ (pow_pos hc k)]
      rw [Real.mul_rpow zero_le_two (pow_nonneg hd'.le k), grid_power hd hc] at hk
      exact hk
    obtain ⟨C, hC⟩ := hb.bddAbove_range
    have hall (k : ℕ) : Φ (2 * d ^ k) ≤ C * c ^ k :=
      (div_le_iff₀ (pow_pos hc k)).mp (hC ⟨k, rfl⟩)
    exact ⟨C, (hpos _ zero_lt_two).trans_le (by simpa using hall 0), hall⟩
  · intro c hc hcq C hC
    rcases lt_or_ge c 1 with hsmall | hlarge
    · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos (hpos _ zero_lt_two) hC) hsmall
      refine ⟨k, ((lt_div_iff₀' hC).mp hk).trans_le (hmono zero_le_two ?_ ?_)⟩
      · exact mul_nonneg zero_le_two (pow_nonneg hd'.le _)
      · exact le_mul_of_one_le_right zero_le_two (one_le_pow₀ hd.le)
    by_contra! hbound
    let a := Real.logb d c
    have ha : a < ρ := (Real.logb_lt_iff_lt_rpow hd hc).mpr hcq
    have hle : Comparison.logOrder Φ ≤ Comparison.logOrder (fun r : ℝ => r ^ a) := by
      refine Comparison.logOrder_le (mul_pos hC hc) ?_ ?_ ?_
      · exact (eventually_gt_atTop (0 : ℝ)).mono hpos
      · exact (eventually_gt_atTop (0 : ℝ)).mono (fun _ h => Real.rpow_pos_of_pos h _)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near hr hd
      have hrad : r ≤ 2 * d ^ (n + 1) :=
        hhi.le.trans (le_mul_of_one_le_left (pow_nonneg hd'.le _) one_le_two)
      have hpow := Real.rpow_le_rpow (pow_nonneg hd'.le n) hlo (Real.logb_nonneg hd hlarge)
      rw [grid_power hd hc] at hpow
      calc
        Φ r ≤ Φ (2 * d ^ (n + 1)) := hmono (zero_le_one.trans hr)
          ((zero_le_one.trans hr).trans hrad) hrad
        _ ≤ C * c ^ (n + 1) := hbound _
        _ = (C * c) * c ^ n := by rw [pow_succ', mul_assoc]
        _ ≤ (C * c) * r ^ a := mul_le_mul_of_nonneg_left hpow (mul_pos hC hc).le
    rw [horder, power_order] at hle
    exact ha.not_ge (EReal.coe_le_coe_iff.mp hle)

end NeonLean.L3
