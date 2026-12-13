module

public import NeonLean.LogModulus

@[expose] public section

/-!
## The maximum log modulus in V5 §§2–3

For an entire function normalized at zero, first maximize the norm on the closed
disk. The maximum is at least one and occurs on its boundary. Taking the real
logarithm of that positive value therefore gives the same number as maximizing
the extended logarithm, including at disks whose boundary contains zeros.
-/

namespace NeonLean
open Metric Filter
open scoped Topology

/-- V5's scalar maximum, used at positive radii with a normalized entire input. -/
noncomputable def maxLog (f : ℂ → ℂ) (R : ℝ) : ℝ :=
  Real.log (sSup ((fun z : ℂ => ‖f z‖) '' closedBall (0 : ℂ) R))

variable {f : ℂ → ℂ} {R : ℝ}

/-- A boundary point witnessing both the norm maximum and its logarithm. -/
theorem maxLog_witness (hf : Differentiable ℂ f) (h0 : f 0 = 1) (hR : 0 < R) :
    ∃ w : ℂ, ‖w‖ = R ∧ 1 ≤ ‖f w‖ ∧ (∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ ‖f w‖) ∧
      Real.log ‖f w‖ = maxLog f R := by
  obtain ⟨w, hw, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    (isBounded_closedBall (x := (0 : ℂ)) (r := R))
    (nonempty_closedBall.mpr hR.le) hf.diffContOnCl
  rw [closure_closedBall] at hmax
  have hs : w ∈ sphere (0 : ℂ) R := frontier_closedBall_subset_sphere hw
  have hnorm : ‖w‖ = R := mem_sphere_zero_iff_norm.mp hs
  have hone : ‖f 0‖ ≤ ‖f w‖ := hmax (mem_closedBall_self hR.le)
  rw [h0, norm_one] at hone
  have hg : IsGreatest ((fun z : ℂ => ‖f z‖) '' closedBall (0 : ℂ) R) ‖f w‖ := by
    refine ⟨⟨w, mem_closedBall_zero_iff.mpr hnorm.le, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hmax hz
  refine ⟨w, hnorm, hone, fun z hz => hmax (mem_closedBall_zero_iff.mpr hz), ?_⟩
  rw [maxLog, hg.csSup_eq]

theorem maxLog_attained (hf : Differentiable ℂ f) (h0 : f 0 = 1) (hR : 0 < R) :
    ∃ z : ℂ, ‖z‖ = R ∧ f z ≠ 0 ∧ Real.log ‖f z‖ = maxLog f R := by
  obtain ⟨w, hw, hw1, _, he⟩ := maxLog_witness hf h0 hR
  exact ⟨w, hw, norm_pos_iff.mp (zero_lt_one.trans_le hw1), he⟩

theorem maxLog_nonneg (hf : Differentiable ℂ f) (h0 : f 0 = 1) (hR : 0 < R) :
    0 ≤ maxLog f R := by
  obtain ⟨w, _, hw1, _, he⟩ := maxLog_witness hf h0 hR
  exact (Real.log_nonneg hw1).trans_eq he

/-- Upper bound for the finite representative. At a zero this only asserts
that Lean's value Real.log 0 = 0 is bounded above. Use logModulus_le_maxLog
for a pointwise statement about the subharmonic function in the manuscript. -/
theorem maxLog_bound (hf : Differentiable ℂ f) (h0 : f 0 = 1) (hR : 0 < R)
    {z : ℂ} (hz : ‖z‖ ≤ R) : Real.log ‖f z‖ ≤ maxLog f R := by
  by_cases h : f z = 0
  · rw [h, norm_zero, Real.log_zero]
    exact maxLog_nonneg hf h0 hR
  obtain ⟨w, _, _, hm, he⟩ := maxLog_witness hf h0 hR
  exact (Real.log_le_log (norm_pos_iff.mpr h) (hm z hz)).trans_eq he

/-- The actual pointwise bound, with value negative infinity at each zero. -/
theorem logModulus_le_maxLog (hf : Differentiable ℂ f) (h0 : f 0 = 1) (hR : 0 < R)
    {z : ℂ} (hz : ‖z‖ ≤ R) : logModulus f z ≤ (maxLog f R : EReal) := by
  by_cases h : f z = 0
  · rw [(logModulus_eq_bot_iff f z).mpr h]
    exact bot_le
  rw [logModulus_of_ne_zero h]
  exact EReal.coe_le_coe_iff.mpr (maxLog_bound hf h0 hR hz)

theorem maxLog_le_sphere (hf : Differentiable ℂ f) (h0 : f 0 = 1) (hR : 0 < R)
    {C : ℝ} (h : ∀ z : ℂ, ‖z‖ = R → f z ≠ 0 → Real.log ‖f z‖ ≤ C) :
    maxLog f R ≤ C := by
  obtain ⟨w, hw, hn, he⟩ := maxLog_attained hf h0 hR
  exact he.symm.trans_le (h w hw hn)

theorem maxLog_le (hf : Differentiable ℂ f) (h0 : f 0 = 1) (hR : 0 < R)
    {C : ℝ} (h : ∀ z : ℂ, ‖z‖ ≤ R → f z ≠ 0 → Real.log ‖f z‖ ≤ C) :
    maxLog f R ≤ C :=
  maxLog_le_sphere hf h0 hR fun z hz hn => h z hz.le hn

theorem maxLog_mono (hf : Differentiable ℂ f) (h0 : f 0 = 1) :
    MonotoneOn (maxLog f) (Set.Ioi 0) := by
  intro a ha b hb hab
  exact maxLog_le hf h0 ha fun z hz _ => maxLog_bound hf h0 hb (hz.trans hab)

/-- For a normalized nonconstant entire function the maximum is strictly
positive on every positive radius, by the strong maximum modulus principle. -/
theorem maxLog_pos (hf : Differentiable ℂ f) (h0 : f 0 = 1) (hne : f ≠ 1) (hR : 0 < R) :
    0 < maxLog f R := by
  by_contra! h
  have hm : IsMaxOn (norm ∘ f) (ball (0 : ℂ) R) 0 := by
    intro z hz
    change ‖f z‖ ≤ ‖f 0‖
    rw [h0, norm_one]
    exact (Real.log_nonpos_iff (norm_nonneg _)).mp
      ((maxLog_bound hf h0 hR (mem_ball_zero_iff.mp hz).le).trans h)
  have he := Complex.eq_const_of_exists_max hf.differentiableOn (mem_ball_self hR) hm
  apply hne
  apply (Complex.analyticOnNhd_univ_iff_differentiable.mpr hf).eq_of_eventuallyEq
    (g := 1) (z₀ := 0) analyticOnNhd_const
  filter_upwards [ball_mem_nhds (0 : ℂ) hR] with z hz
  exact (show f z = f 0 from he hz).trans h0

/-- V5's boundary definition of M as a maximum of an extended-real function. -/
theorem maxLog_isGreatest_sphere (hf : Differentiable ℂ f) (h0 : f 0 = 1) (hR : 0 < R) :
    IsGreatest (logModulus f '' sphere (0 : ℂ) R) (maxLog f R : EReal) := by
  obtain ⟨w, hw, hn, he⟩ := maxLog_attained hf h0 hR
  refine ⟨⟨w, mem_sphere_zero_iff_norm.mpr hw, ?_⟩, ?_⟩
  · rw [logModulus_of_ne_zero hn, he]
  · rintro _ ⟨z, hz, rfl⟩
    exact logModulus_le_maxLog hf h0 hR (mem_sphere_zero_iff_norm.mp hz).le

theorem maxLog_isGreatest_disk (hf : Differentiable ℂ f) (h0 : f 0 = 1) (hR : 0 < R) :
    IsGreatest (logModulus f '' closedBall (0 : ℂ) R) (maxLog f R : EReal) := by
  obtain ⟨w, hw, hn, he⟩ := maxLog_attained hf h0 hR
  refine ⟨⟨w, mem_closedBall_zero_iff.mpr hw.le, ?_⟩, ?_⟩
  · rw [logModulus_of_ne_zero hn, he]
  · rintro _ ⟨z, hz, rfl⟩
    exact logModulus_le_maxLog hf h0 hR (mem_closedBall_zero_iff.mp hz)

theorem maxLog_eq_sSup_logModulus_sphere (hf : Differentiable ℂ f) (h0 : f 0 = 1)
    (hR : 0 < R) :
    (maxLog f R : EReal) = sSup (logModulus f '' sphere (0 : ℂ) R) :=
  (maxLog_isGreatest_sphere hf h0 hR).csSup_eq.symm

theorem maxLog_eq_sSup_logModulus_disk (hf : Differentiable ℂ f) (h0 : f 0 = 1)
    (hR : 0 < R) :
    (maxLog f R : EReal) = sSup (logModulus f '' closedBall (0 : ℂ) R) :=
  (maxLog_isGreatest_disk hf h0 hR).csSup_eq.symm

end NeonLean
