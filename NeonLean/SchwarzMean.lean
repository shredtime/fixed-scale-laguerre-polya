module

public import Mathlib

@[expose] public section

/-! Schwarz's formula estimated using the absolute mean of the real part.
The unknown imaginary constant cancels by subtraction at the center. -/
namespace NeonLean.Comparison
open Metric InnerProductSpace

/-- Estimate the Schwarz integral at a pole strictly inside the circle. -/
private theorem schwarz_integral_le {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : ‖z‖ < s)
    {g : ℂ → ℝ} (hg : ContinuousOn g (sphere 0 s))
    {C : ℝ} (hC : 0 ≤ C) (hbound : s + ‖z‖ ≤ C * (s - ‖z‖)) :
    ‖Real.circleAverage (fun w => herglotzRieszKernel 0 z w • (g w : ℂ)) 0 s‖ ≤
      C * Real.circleAverage (fun w => |g w|) 0 s := by
  have hn : z ∉ sphere (0 : ℂ) |s| := by
    rw [abs_of_pos hs, mem_sphere_zero_iff_norm]
    exact hz.ne
  have hg' : ContinuousOn (fun w => (g w : ℂ)) (sphere 0 |s|) := by
    rw [abs_of_pos hs]
    exact Complex.continuous_ofReal.comp_continuousOn hg
  have hi : ContinuousOn (fun w => herglotzRieszKernel 0 z w • (g w : ℂ)) (sphere 0 |s|) :=
    (continuousOn_herglotzRieszKernel_sphere hn).smul hg'
  refine Real.norm_circleAverage_le_circleAverage_norm.trans ?_
  change _ ≤ C • Real.circleAverage (fun w => |g w|) 0 s
  rw [← Real.circleAverage_fun_smul]
  refine Real.circleAverage_mono hi.norm.circleIntegrable'
    ((hg.abs.circleIntegrable hs.le).const_smul (a := C)) ?_
  intro w hw
  rw [abs_of_pos hs, mem_sphere_zero_iff_norm] at hw
  have hsub : s - ‖z‖ ≤ ‖w - z‖ := by rw [← hw]; exact norm_sub_norm_le w z
  have hK : ‖herglotzRieszKernel 0 z w‖ ≤ C := by
    rw [herglotzRieszKernel_def, sub_zero, sub_zero, norm_div]
    apply (div_le_iff₀ ((sub_pos.mpr hz).trans_le hsub)).mpr
    refine (norm_add_le _ _).trans ?_
    rw [hw]
    exact hbound.trans (mul_le_mul_of_nonneg_left hsub hC)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right hK (abs_nonneg _)

/-- On the indicated smaller disk, an analytic function's variation from its
central value is bounded by twelve times the boundary mean of |Re G|. -/
theorem schwarz_mean {s R : ℝ} (hR : 0 < R) (hs : 3*R/2 < s) {G : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G (closedBall 0 s)) {z : ℂ} (hz : ‖z‖ ≤ 5*R/4) :
    ‖G z - G 0‖ ≤ 12 * Real.circleAverage (fun w => |(G w).re|) 0 s := by
  have hs' : 0 < s := by linarith
  have hz' : ‖z‖ < s := by linarith
  let g : ℂ → ℝ := fun w => (G w).re
  have hc : ContinuousOn g (sphere 0 s) :=
    Complex.continuous_re.comp_continuousOn (hG.continuousOn.mono sphere_subset_closedBall)
  have hi : CircleIntegrable (fun w => (g w : ℂ)) 0 s :=
    (Complex.continuous_ofReal.comp_continuousOn hc).circleIntegrable hs'.le
  have hh : HarmonicOnNhd g (closedBall 0 s) := fun w hw => (hG w hw).harmonicAt_re
  let F := fun x => Real.circleAverage (fun w => herglotzRieszKernel 0 x w • (g w : ℂ)) 0 s
  have hn : ∀ x ∈ ball (0 : ℂ) s, x ∉ sphere (0 : ℂ) |s| := by
    intro x hx
    rw [abs_of_pos hs', mem_sphere_zero_iff_norm]
    exact (mem_ball_zero_iff.mp hx).ne
  have hF : AnalyticOnNhd ℂ F (ball 0 s) :=
    (analyticOnNhd_circleAverage_herglotzRieszKernel_smul hi).mono (fun x hx => hn x hx)
  have hre : ∀ x ∈ ball (0 : ℂ) s, ((G - F) x).re = 0 := by
    intro x hx
    change (G x - F x).re = 0
    rw [Complex.sub_re]
    apply sub_eq_zero.mpr
    exact ((re_circleAverage_herglotzRieszKernel_smul (hc.circleIntegrable hs'.le)
      (hn x hx)).trans (hh.circleAverage_re_herglotzRieszKernel_smul hx)).symm
  obtain ⟨c, he⟩ := ((hG.mono ball_subset_closedBall).sub hF).eq_const_of_re_eq_const
    hre isOpen_ball (isConnected_ball hs')
  have heq : G z - G 0 = F z - F 0 := by
    have h₁ : G z - F z = c := he z (mem_ball_zero_iff.mpr hz')
    have h₂ : G 0 - F 0 = c := he 0 (mem_ball_self hs')
    linear_combination h₁ - h₂
  have h₁ := schwarz_integral_le hs' hz' hc (C := 11) (by norm_num) (by linarith)
  have h₂ := schwarz_integral_le hs' (z := 0) (by simpa using hs') hc
    (C := 1) zero_le_one (by simp)
  rw [heq]
  refine (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  change 11 * Real.circleAverage (fun w => |g w|) 0 s +
    1 * Real.circleAverage (fun w => |g w|) 0 s = 12 * Real.circleAverage (fun w => |g w|) 0 s
  ring

end NeonLean.Comparison
