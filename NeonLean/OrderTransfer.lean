module

public import NeonLean.GrowthComparison
public import NeonLean.AxisOrder

@[expose] public section

/-! The order equality at the start of V5 §5 follows directly from (4.1).
Even the order transfer does not need prior finiteness. -/
namespace NeonLean.Recurrence.EvenTest
open Filter Comparison

theorem axis_order_eq {bs : List ℝ} {f : ℂ → ℂ} (h : EvenTest bs f) (hne : f ≠ 1) :
    logOrder (axisGrowth bs f) = logOrder (maxLog f) := by
  have hp : ∀ᶠ r in atTop, 0 < axisGrowth bs f r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact h.axis_pos hne hr
  have hm : ∀ᶠ r in atTop, 0 < maxLog f r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact maxLog_pos h.entire.1 h.normalized hne hr
  have hn : 0 < bs.length := List.length_pos_iff.mpr h.admissible.1
  apply le_antisymm
  · refine logOrder_le (show 0 < 2*(bs.length : ℝ) by positivity) hp hm ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact h.axis_le_maxLog hr
  · refine logOrder_le_double (growthFactor_pos bs.length) hm hp ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact h.reverse_comparison hr

end NeonLean.Recurrence.EvenTest
