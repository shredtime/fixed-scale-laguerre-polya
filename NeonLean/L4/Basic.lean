module

public import NeonLean.L4.Base

@[expose] public section

/-! Geometry and analytic differentiation on the exhaustion disks. -/
namespace NeonLean.L4
open Metric Filter
open scoped Topology
noncomputable section

theorem rad_pos (n : ℕ) : 0 < rad n := by unfold rad; positivity

theorem rad_top : Tendsto rad atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

theorem half_top : Tendsto (fun n => rad n / 2) atTop atTop :=
  rad_top.atTop_div_const zero_lt_two

namespace Cutoff
variable {f : ℂ → ℂ} (a : Cutoff f)

theorem ne_center {x : ℝ} (hx : f x ≠ 0) {n : ℕ} {t : ℝ} (ht : t ∈ a.F n) : t ≠ x := by
  rintro rfl
  exact hx ((a.mem n t).mp ht).1

theorem ne_zero (h0 : f 0 = 1) {n : ℕ} {t : ℝ} (ht : t ∈ a.F n) : t ≠ 0 :=
  a.ne_center (x := 0) (by simp [h0]) ht

theorem mono : Monotone a.F := by
  intro i j hij t ht
  obtain ⟨hf, hb⟩ := (a.mem i t).mp ht
  exact (a.mem j t).mpr ⟨hf, hb.trans (by unfold rad; gcongr)⟩

theorem shift_mem {n : ℕ} {x : ℝ} {z : ℂ} (hr : |x| < rad n / 2)
    (hz : z ∈ ball (0 : ℂ) (rad n / 2)) :
    (↑x + z) ∈ ball (0 : ℂ) (rad n) ∧ (↑x - z) ∈ ball (0 : ℂ) (rad n) := by
  have hb : ‖(x : ℂ)‖ + ‖z‖ < rad n := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith only [hr, mem_ball_zero_iff.mp hz]
  exact ⟨mem_ball_zero_iff.mpr ((norm_add_le _ _).trans_lt hb),
    mem_ball_zero_iff.mpr ((norm_sub_le _ _).trans_lt hb)⟩

theorem analytic (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (rad n)) :
    AnalyticAt ℂ (a.g n) z :=
  (a.holo n).analyticOnNhd isOpen_ball z hz

theorem real_mem {n : ℕ} {x : ℝ} (hr : |x| < rad n) :
    (x : ℂ) ∈ ball (0 : ℂ) (rad n) := mem_ball_zero_iff.mpr (by simpa using hr)

theorem H_even (n : ℕ) (x : ℝ) : Function.Even (a.H n x) := by
  intro z
  simp only [H, sub_neg_eq_add, ← sub_eq_add_neg, add_comm]

theorem H_zero (n : ℕ) (x : ℝ) : a.H n x 0 = 0 := by simp [H]; ring

theorem H_holo {n : ℕ} {x : ℝ} (hr : |x| < rad n / 2) :
    DifferentiableOn ℂ (a.H n x) (ball 0 (rad n / 2)) := by
  intro z hz
  obtain ⟨hp, hm⟩ := shift_mem hr hz
  exact ((((a.analytic n hp).differentiableAt.comp z
    (differentiableAt_const _ |>.add differentiableAt_id)).add
    ((a.analytic n hm).differentiableAt.comp z
      (differentiableAt_const _ |>.sub differentiableAt_id))).sub_const _).differentiableWithinAt

theorem H_second {n : ℕ} {x : ℝ} {z : ℂ} (hr : |x| < rad n / 2)
    (hz : z ∈ ball (0 : ℂ) (rad n / 2)) :
    deriv (deriv (a.H n x)) z =
    deriv (deriv (a.g n)) (↑x + z) + deriv (deriv (a.g n)) (↑x - z) := by
  have h : deriv (a.H n x) =ᶠ[𝓝 z] fun w =>
      deriv (a.g n) (↑x + w) - deriv (a.g n) (↑x - w) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    obtain ⟨hp, hm⟩ := shift_mem hr hw
    have hd := ((((a.analytic n hp).differentiableAt.hasDerivAt).comp w
      ((hasDerivAt_id' w).const_add (x : ℂ))).add
      (((a.analytic n hm).differentiableAt.hasDerivAt).comp w
        ((hasDerivAt_id' w).const_sub (x : ℂ)))).sub_const (2 * a.g n x)
    rw [show deriv (a.H n x) w = _ from hd.deriv]
    simp only [mul_one, mul_neg, sub_eq_add_neg]
  obtain ⟨hp, hm⟩ := shift_mem hr hz
  rw [h.deriv_eq]
  have hd := (((a.analytic n hp).deriv.differentiableAt.hasDerivAt).comp z
    ((hasDerivAt_id' z).const_add (x : ℂ))).sub
    (((a.analytic n hm).deriv.differentiableAt.hasDerivAt).comp z
      ((hasDerivAt_id' z).const_sub (x : ℂ)))
  simpa only [Function.comp_def, Pi.sub_def, mul_one, mul_neg, sub_neg_eq_add] using hd.deriv

end Cutoff
end
end NeonLean.L4
