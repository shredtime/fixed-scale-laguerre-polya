module

public import NeonLean.L3.Homogenize
public import NeonLean.L3.Angular
public import NeonLean.L3.Quartic
public import NeonLean.L3.Vertical

@[expose] public section

/-! Exclusion of superquadratic order. This proof needs the circle inequality
and positive-height comparison. It is independent of the submean proof. -/
namespace NeonLean
open Filter
open scoped Topology
noncomputable section

namespace L3
theorem rigidity {bs : List ℝ} {ρ A : ℝ} (hb : Admissible bs)
    (hA : 0 < A) (h : Inequalities bs (fun w => w ^ (ρ : ℂ) * (A : ℂ)) 1) : ρ ≤ 2 := by
  by_contra! h2
  rcases lt_trichotomy ρ 4 with hl | he | hh
  · exact exclude_low hb h2 hl hA h
  · subst ρ
    exact exclude_four hb hA h
  · exact exclude_high hb hh hA h

end L3

namespace Recurrence.EvenTest
variable {bs : List ℝ} {f : ℂ → ℂ}

/-- Exact logarithmic order bound, including all mixed-scale lists. -/
theorem order_le_two (h : EvenTest bs f) :
    Comparison.logOrder (maxLog f) ≤ ((2 : ℝ) : EReal) := by
  by_cases hu : f = 1
  · rw [hu, L3.unit_order]
    exact EReal.coe_nonneg.mpr zero_le_two
  obtain ⟨ρ, A, he, _, hA, _, ht⟩ := L3.homogenize h hu
  rw [he]
  exact EReal.coe_le_coe_iff.mpr (L3.rigidity h.admissible hA ht)

/-- Every strictly larger power eventually dominates M. No finite type
at the critical exponent is asserted. -/
theorem eventual_power (h : EvenTest bs f) {p : ℝ} (hp : 2 < p) :
    ∀ᶠ R : ℝ in atTop, maxLog f R ≤ R ^ p := by
  have hlt := h.order_le_two.trans_lt (EReal.coe_lt_coe_iff.mpr hp)
  unfold Comparison.logOrder at hlt
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_lt_of_limsup_lt hlt] with R hR he
  rcases lt_or_ge 0 (maxLog f R) with hpos | hn
  · exact ((Real.logb_lt_iff_lt_rpow hR hpos).mp (EReal.coe_lt_coe_iff.mp he)).le
  exact hn.trans (Real.rpow_pos_of_pos (zero_lt_one.trans hR) _).le

theorem fourth_vanishes (h : EvenTest bs f) :
    Tendsto (fun R : ℝ => maxLog f R / R ^ 4) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact div_nonneg (maxLog_nonneg h.entire.1 h.normalized hR) (by positivity)
  · filter_upwards [eventually_gt_atTop (0 : ℝ),
      h.eventual_power (show (2 : ℝ) < (↑(3 : ℕ) : ℝ) by norm_num)] with R hR he
    rw [Real.rpow_natCast] at he
    calc maxLog f R / R ^ 4 ≤ R ^ 3 / R ^ 4 :=
          div_le_div_of_nonneg_right he (by positivity)
      _ = R⁻¹ := by field_simp

end Recurrence.EvenTest

/-- V5 §6 for the actual polynomial coefficient test, at every eligible center.
There is no condition on the order of f, its type, or the number of its zeros. -/
theorem manuscript_order_le_two (s : GroupedScales) (r : ℕ) (c : ℝ) (hc : 0 < c)
    (f : ℂ → ℂ) (hf : IsRealEntire f) (ht : PolynomialTestNonneg (s.polynomial r c) f) :
    (f ≠ 0 → ∃ a : ℝ, f a ≠ 0) ∧
    ∀ a : ℝ, f a ≠ 0 →
      let ψ := normalizedPair f a
      Comparison.logOrder (maxLog ψ) ≤ ((2 : ℝ) : EReal) ∧
      (∀ p : ℝ, 2 < p → ∀ᶠ R : ℝ in atTop, maxLog ψ R ≤ R ^ p) ∧
      Tendsto (fun R : ℝ => maxLog ψ R / R ^ 4) atTop (𝓝 0) := by
  rw [s.polynomial_eq, polynomialTestNonneg_iff _ _ hc] at ht
  obtain ⟨d, hd, hm, hle⟩ := s.admissible.normalize_scales
  refine ⟨fun hn => (eventually_real_nonzero hf.1 hn 0).exists, ?_⟩
  intro a ha
  have h := ht.even_pair s.admissible hf hd hm hle ha
  exact ⟨h.order_le_two, fun _ hp => h.eventual_power hp, h.fourth_vanishes⟩

end
end NeonLean
