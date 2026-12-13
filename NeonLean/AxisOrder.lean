module

public import Mathlib

@[expose] public section

/-! The logarithmic order in V5 §§3–5 and comparison up to constants. -/
namespace NeonLean.Comparison
open Filter
open scoped Topology

/-- The comparison theorem uses this expression only for eventually positive functions. -/
noncomputable def logOrder (M : ℝ → ℝ) : EReal :=
  limsup (fun s : ℝ => ((Real.log (M s) / Real.log s : ℝ) : EReal)) atTop

/-- Eventual domination by a fixed positive multiple at a fixed positive
dilation transfers to order. The argument also applies to infinite orders. -/
theorem logOrder_le_dilation {M N : ℝ → ℝ} {C d : ℝ} (hc : 0 < C) (hd : 0 < d)
    (hm : ∀ᶠ r in atTop, 0 < M r) (hne : ∀ᶠ r in atTop, 0 < N r)
    (h : ∀ᶠ r in atTop, M r ≤ C * N (d * r)) : logOrder M ≤ logOrder N := by
  by_contra! hgap
  obtain ⟨a, hNa, haM⟩ := EReal.exists_between_coe_real hgap
  let B := Real.log C + a * Real.log d
  have hsmall : Tendsto (fun r : ℝ => B / Real.log r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hlim : Tendsto (fun r : ℝ => B / Real.log r + a) atTop (𝓝 a) := by
    simpa only [zero_add] using hsmall.add_const a
  have hdil : Tendsto (fun r : ℝ => d * r) atTop atTop := tendsto_id.const_mul_atTop hd
  unfold logOrder at hNa haM
  apply haM.not_ge
  rw [← (EReal.tendsto_coe.mpr hlim).limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), hm, hdil.eventually hne, h,
      hdil.eventually (eventually_gt_atTop (1 : ℝ)),
      hdil.eventually (eventually_lt_of_limsup_lt hNa)] with r hr hm' hn' hmn hdr ha
  have hlog := Real.log_pos hr
  have hna := (div_lt_iff₀ (Real.log_pos hdr)).mp (EReal.coe_lt_coe_iff.mp ha)
  have hlogN := Real.log_le_log hm' hmn
  rw [Real.log_mul hc.ne' hn'.ne'] at hlogN
  rw [Real.log_mul hd.ne' (zero_lt_one.trans hr).ne'] at hna
  apply EReal.coe_le_coe_iff.mpr
  rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ hlog]
  unfold B
  linarith only [hlogN, hna]

/-- Same-radius comparison. -/
theorem logOrder_le {M N : ℝ → ℝ} {C : ℝ} (hc : 0 < C)
    (hm : ∀ᶠ r in atTop, 0 < M r) (hne : ∀ᶠ r in atTop, 0 < N r)
    (h : ∀ᶠ r in atTop, M r ≤ C * N r) : logOrder M ≤ logOrder N :=
  logOrder_le_dilation hc zero_lt_one hm hne (by simpa only [one_mul] using h)

/-- The radius doubling of the V5 reverse growth comparison. -/
theorem logOrder_le_double {M N : ℝ → ℝ} {C : ℝ} (hc : 0 < C)
    (hm : ∀ᶠ r in atTop, 0 < M r) (hne : ∀ᶠ r in atTop, 0 < N r)
    (h : ∀ᶠ r in atTop, M r ≤ C * N (2*r)) : logOrder M ≤ logOrder N :=
  logOrder_le_dilation hc zero_lt_two hm hne h

end NeonLean.Comparison
