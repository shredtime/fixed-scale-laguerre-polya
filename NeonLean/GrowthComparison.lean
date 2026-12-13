module

public import NeonLean.DiskComparison
public import NeonLean.ScaleAxis

@[expose] public section

/-! Alternative proof of V5 §4, Lemma 5. The comparison holds at every
positive radius. This module does not import the finite-order recurrence. -/
namespace NeonLean
open Comparison Recurrence
noncomputable section

/-- A convenient uniform constant. The divisor two converts from the sum
of logs to the logarithm of the even shifted product. -/
def growthFactor (n : ℕ) : ℝ := (1+60*((n : ℝ)+2))/2

theorem growthFactor_pos (n : ℕ) : 0 < growthFactor n := by
  unfold growthFactor
  positivity

namespace Recurrence.EvenTest
variable {bs : List ℝ} {f : ℂ → ℂ}

/-- The difficult direction of (4.1), including the case of zero axis growth. -/
theorem reverse_comparison (h : EvenTest bs f) {R : ℝ} (hR : 0 < R) :
    maxLog f R ≤ growthFactor bs.length * axisGrowth bs f (2*R) := by
  have hn := (h.axis_properties.2.2.2 (2*R) (by positivity)).1
  have he : 0 ≤ axisGrowth bs f (2*R) / 2 := div_nonneg hn zero_le_two
  refine (of_scaleLog_bound h.admissible.2 h.le_one h.largest h.entire.1 h.normalized
    hR he (fun _ hz hne => h.scaleLog_le_axis hz hne)).trans_eq ?_
  unfold growthFactor
  ring

/-- Both estimates of V5 (4.1), with a common range of every positive radius. -/
theorem growth_comparison (h : EvenTest bs f) :
    ∀ R : ℝ, 0 < R →
      maxLog f R ≤ growthFactor bs.length * axisGrowth bs f (2*R) ∧
      axisGrowth bs f R ≤ 2 * (bs.length : ℝ) * maxLog f R :=
  fun _ hR => ⟨h.reverse_comparison hR, h.axis_le_maxLog hR⟩

/-- No eventual cutoff is needed to take the logarithm on the nonconstant branch. -/
theorem axis_pos (h : EvenTest bs f) (hne : f ≠ 1) {R : ℝ} (hR : 0 < R) :
    0 < axisGrowth bs f R := by
  have hl := (maxLog_pos h.entire.1 h.normalized hne (half_pos hR)).trans_le
    (h.reverse_comparison (half_pos hR))
  rw [mul_div_cancel₀ R (two_ne_zero : (2 : ℝ) ≠ 0)] at hl
  exact pos_of_mul_pos_right hl (growthFactor_pos _).le

end Recurrence.EvenTest
end
end NeonLean
