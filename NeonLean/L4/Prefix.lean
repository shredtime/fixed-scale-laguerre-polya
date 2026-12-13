module

public import NeonLean.L4.Tails
public import NeonLean.L4.AxisSign

@[expose] public section

/-! The imaginary-axis estimate retains an arbitrary fixed finite cutoff.
Only after passing to the limit in the larger cutoff do we use the scales.
This prevents any exchange of the infinite sum with a radial limit. -/
namespace NeonLean.L4.Cutoff
open Metric Filter Recurrence
open scoped Topology
noncomputable section

variable {bs : List ℝ} {f : ℂ → ℂ} (a : Cutoff f)

/-- The error contributed by each further zero has the favorable sign. -/
private theorem discard (m : ℝ → ℕ) (x y : ℝ) {E F : Finset ℝ} (he : E ⊆ F) :
    (∑ t ∈ F, (m t : ℝ) * Real.log (1 + y ^ 2 / (t - x) ^ 2)) -
      (∑ t ∈ F, (m t : ℝ) / (t - x) ^ 2) * y ^ 2 ≤
    (∑ t ∈ E, (m t : ℝ) * Real.log (1 + y ^ 2 / (t - x) ^ 2)) -
      (∑ t ∈ E, (m t : ℝ) / (t - x) ^ 2) * y ^ 2 := by
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum_of_subset_of_nonpos he ?_
  intro t _ _
  apply sub_nonpos.mpr
  have ha : Real.log (1 + y ^ 2 / (t - x) ^ 2) ≤ y ^ 2 / (t - x) ^ 2 := by
    simpa only [add_sub_cancel_left] using
      Real.log_le_sub_one_of_pos (show 0 < 1 + y ^ 2 / (t - x) ^ 2 by positivity)
  exact (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (m t))).trans_eq (by ring)

theorem prefix_axis (hf : IsRealEntire f) (h0 : f 0 = 1) (x : ℝ) (hx : f x ≠ 0)
    (hp : EvenTest bs (normalizedPair f x)) (k : ℕ) (hk : |x| < rad k) (y : ℝ) :
    Real.log ‖normalizedPair f x (Complex.I * y)‖ ≤
      -a.D k x * y ^ 2 + ∑ t ∈ a.F k, (a.m t : ℝ) * Real.log (1 + y ^ 2 / (t - x) ^ 2) := by
  let E (n : ℕ) := a.H n x (Complex.I * y) - (a.D n x : ℂ) * (Complex.I * y) ^ 2
  have hE : Tendsto (fun n => (E n).re) atTop (𝓝 0) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      ((a.tails hf h0 x hx hp).1.tendsto_at (Set.mem_univ (Complex.I * (y : ℂ))))
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds (x :=
      Real.log ‖normalizedPair f x (Complex.I * y)‖))
    (show Tendsto (fun n => (E n).re + (-a.D k x * y ^ 2 +
      ∑ t ∈ a.F k, (a.m t : ℝ) * Real.log (1 + y ^ 2 / (t - x) ^ 2))) atTop _ by
        simpa only [zero_add] using hE.add_const (-a.D k x * y ^ 2 +
          ∑ t ∈ a.F k, (a.m t : ℝ) * Real.log (1 + y ^ 2 / (t - x) ^ 2)))
  filter_upwards [eventually_ge_atTop k, half_top.eventually (eventually_gt_atTop |x|),
    half_top.eventually (eventually_gt_atTop |y|)] with n hn hr hy
  have e : (E n).re = (a.H n x (Complex.I * y)).re + a.D n x * y ^ 2 := by
    simp [E, mul_pow, Complex.I_sq, ← Complex.ofReal_pow]
  rw [a.pair_axis h0 n x hx hr y hy, e, a.curvature hf k x hx hk,
    a.curvature hf n x hx (hr.trans (half_lt_self (rad_pos n)))]
  unfold invSum
  linarith only [discard a.m x y (a.mono hn)]

/-- Every finite quotient has nonpositive logarithmic curvature at each
eligible real point of its zero-free disk. -/
theorem sign (hf : IsRealEntire f) (h0 : f 0 = 1) (x : ℝ) (hx : f x ≠ 0)
    (hp : EvenTest bs (normalizedPair f x)) (k : ℕ) (hk : |x| < rad k) : a.D k x ≤ 0 :=
  sign_of_axis hp (a.F k) a.m x (a.D k x) (a.prefix_axis hf h0 x hx hp k hk)

/-- Density is used for a fixed cutoff. Evaluation at a removed real zero
is evaluation of a smooth logarithm of K, never of log f there. -/
theorem sign_all (hf : IsRealEntire f) (h0 : f 0 = 1)
    (hp : ∀ x : ℝ, f x ≠ 0 → EvenTest bs (normalizedPair f x))
    (n : ℕ) (x : ℝ) (hx : |x| < rad n) : a.D n x ≤ 0 := by
  have hn : f ≠ 0 := by intro he; simp [he] at h0
  have hc : ContinuousAt (a.D n) x := Complex.continuous_re.continuousAt.comp
    (((a.analytic n (real_mem hx)).deriv.deriv.continuousAt).comp
      Complex.continuous_ofReal.continuousAt)
  apply le_of_tendsto (hc.continuousWithinAt (s := {x}ᶜ))
  filter_upwards [eventually_real_nonzero hf.1 hn x,
    (continuous_abs.continuousWithinAt (x := x) (s := {x}ᶜ)).eventually (gt_mem_nhds hx)]
    with y hy hr
  exact a.sign hf h0 y hy (hp y hy) n hr

end
end NeonLean.L4.Cutoff
