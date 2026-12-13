module

public import NeonLean.AxisControl
public import NeonLean.ContractedProduct
public import NeonLean.FiniteOrder

@[expose] public section

/-! The two disk radii and the change of variables in the L1 proof.
All constants in the recurrence are chosen before the function and radius. -/
namespace NeonLean.Recurrence
open Metric Filter
noncomputable section

variable {bs : List ℝ} {f : ℂ → ℂ} {d R : ℝ}

/-- The worst possible average loss in the contracted product is paid for
using its normalized value at the origin. Only the largest scale is left. -/
theorem Gap.disk_step (hd : Gap bs d) {C : ℝ} (hC : 0 < C)
    (h : EvenTest bs f) (hr : 0 < R)
    (haxis : Real.log ‖f (Complex.I * R)‖ ≤ C * maxLog f ((1-2*d)*R)) :
    maxLog f ((1-d)*R) ≤
      ((bs.count 1 : ℝ) * C + bs.length + (1/d)^2 * bs.length) * maxLog f ((1-2*d)*R) := by
  let M := maxLog f ((1-2*d)*R)
  let k : ℝ := bs.count 1
  let n : ℝ := bs.length
  have hM : 0 ≤ M := maxLog_nonneg h.entire.1 h.normalized (mul_pos hd.inner_pos hr)
  have hk : 1 ≤ k := by
    unfold k
    exact_mod_cast (show 1 ≤ bs.count (1 : ℝ) from List.count_pos_iff.mpr h.largest)
  have hn : 0 ≤ n := by unfold n; positivity
  have hub : ∀ w : ℂ, ‖w‖ ≤ R → Real.log ‖contractedProduct bs f w‖ ≤ n * M :=
    fun _ hw => contractedProduct_bound h.entire.1 h.normalized h.admissible
      hd.smaller hd.inner_pos hr hw
  have hI := hub (Complex.I * R) (by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_of_nonneg hr.le])
  refine maxLog_le h.entire.1 h.normalized (mul_pos hd.outer_pos hr) ?_
  intro z hz _
  have hrad : ‖z‖ + d*R ≤ R := by linarith only [hz]
  have hmix : ∀ w ∈ ball (0 : ℂ) R, contractedProduct bs f w ≠ 0 → f w ≠ 0 →
      k * Real.log ‖f w‖ + Real.log ‖contractedProduct bs f w‖ ≤ (k*C+n)*M := by
    intro w hw hp hwf
    have hwR : ‖w‖ ≤ R := (mem_ball_zero_iff.mp hw).le
    refine (contractedProduct_mixed h.entire h.normalized h.test h.even hr hwR hp hwf).trans ?_
    rw [add_mul, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left haxis (zero_le_one.trans hk)) hI
  have he := disk_log_mixed_upper (contractedProduct_differentiable bs h.entire.1)
    (contractedProduct_zero bs h.normalized) (mul_pos hd.pos hr) hr hrad (mul_nonneg hn hM)
    (fun w hw => hub w (mem_ball_zero_iff.mp hw).le) h.entire.1 h.normalized hk
    (show 0 ≤ (k*C+n)*M by positivity) hmix
  rw [show R / (d * R) = 1/d by field_simp [hr.ne', hd.pos.ne']] at he
  refine he.trans_eq ?_
  change (k*C+n)*M + (1/d)^2 * (n*M) = (k*C+n+(1/d)^2*n)*M
  ring

/-- The all-positive-radii recurrence, uniform in the function. -/
theorem uniform_step (hb : Admissible bs) (hle : ∀ b ∈ bs, b ≤ 1) :
    ∃ K κ : ℝ, 1 < K ∧ 0 < κ ∧ κ < 1 ∧
      ∀ {f : ℂ → ℂ}, EvenTest bs f → ∀ s : ℝ, 0 < s →
        maxLog f s ≤ K * maxLog f (κ * s) := by
  obtain ⟨d, hd⟩ := gap_exists hb.2 hle
  obtain ⟨C, hC, haxis⟩ := hd.axis_control
  let B := (bs.count 1 : ℝ) * C + bs.length + (1/d)^2 * bs.length
  have hB : 0 ≤ B := by unfold B; positivity
  have hp := hd.outer_pos
  have hκ := div_pos hd.inner_pos hp
  refine ⟨B + 2, (1-2*d)/(1-d), by linarith, hκ, (div_lt_one hp).mpr ?_, ?_⟩
  · linarith [hd.pos]
  intro f h s hs
  have hr := div_pos hs hp
  have hstep := hd.disk_step hC h hr (haxis h hr)
  rw [show (1-d)*(s/(1-d)) = s by field_simp [hp.ne'],
    show (1-2*d)*(s/(1-d)) = (1-2*d)/(1-d)*s by ring] at hstep
  exact hstep.trans (mul_le_mul_of_nonneg_right (show B ≤ B + 2 by linarith)
    (maxLog_nonneg h.entire.1 h.normalized (mul_pos hκ hs)))

/-- Discharge the former analytic premise of the scalar iteration. -/
theorem uniform_recurrence (hb : Admissible bs) (hle : ∀ b ∈ bs, b ≤ 1) :
    ∃ K κ : ℝ, ∀ {f : ℂ → ℂ}, EvenTest bs f → RadiusRecurrence (maxLog f) K κ := by
  obtain ⟨K, κ, hK, hκ, hlt, hstep⟩ := uniform_step hb hle
  exact ⟨K, κ, fun h => ⟨maxLog_mono h.entire.1 h.normalized, hK, hκ, hlt,
    fun s hs => hstep h s (zero_lt_one.trans_le hs)⟩⟩

theorem EvenTest.recurrence (h : EvenTest bs f) :
    ∃ K κ : ℝ, RadiusRecurrence (maxLog f) K κ := by
  obtain ⟨K, κ, hu⟩ := uniform_recurrence h.admissible h.le_one
  exact ⟨K, κ, hu h⟩

theorem EvenTest.polynomial_bound (h : EvenTest bs f) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ s : ℝ, 1 ≤ s → maxLog f s ≤ C * s ^ N := by
  obtain ⟨_, _, hr⟩ := h.recurrence
  exact hr.polynomial_bound

/-- As in §3 the order formula is used only in the nonconstant case. -/
theorem EvenTest.finite_order (h : EvenTest bs f) (hne : f ≠ 1) :
    let ρ := limsup (fun s : ℝ => ((Real.log (maxLog f s) / Real.log s : ℝ) : EReal)) atTop
    0 ≤ ρ ∧ ρ < ⊤ := by
  obtain ⟨_, _, hr⟩ := h.recurrence
  obtain ⟨hl, hu⟩ := hr.log_order_bounds (maxLog_pos h.entire.1 h.normalized hne zero_lt_one)
  exact ⟨hl, hu.trans_lt (EReal.coe_lt_top _)⟩

end
end NeonLean.Recurrence
