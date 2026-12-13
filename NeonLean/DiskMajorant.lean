module

public import Mathlib

@[expose] public section

/-! L2. A harmonic majorant for the logarithm of the modulus. Canonical disk
factors encode multiplicities, and only boundary equality is needed from the
factorization. The maximum principle is applied to f/g with g zero-free. -/
namespace NeonLean.Comparison
open Complex MeromorphicOn Metric InnerProductSpace

variable {f g : ℂ → ℂ} {s : ℝ}

private theorem canonical_boundary (hf : Differentiable ℂ f) (hs : 0 < s)
    (hn : ∀ z ∈ sphere (0 : ℂ) s, f z ≠ 0) (D : ECanonicalDecomp f g s)
    {z : ℂ} (hz : z ∈ sphere (0 : ℂ) s) :
    Real.log ‖g z‖ = Real.log ‖f z‖ := by
  have hdiv : ∀ w : ℂ, divisor f (sphere 0 s) w = 0 := by
    intro w
    by_cases hw : w ∈ sphere (0 : ℂ) s
    · have ha : AnalyticOnNhd ℂ f (sphere 0 s) := fun x _ => hf.analyticAt x
      rw [ha.divisor_apply hw, (hf.analyticAt w).analyticOrderAt_eq_zero.mpr (hn w hw)]
      simp
    · by_contra hne
      exact hw ((divisor f (sphere 0 s)).supportWithinDomain hne)
  have hsum : (∑ᶠ w, (divisor f (ball 0 s) w : ℝ) * Real.log ‖canonicalFactor s w z‖) = 0 := by
    apply finsum_eq_zero_of_forall_eq_zero
    intro w
    by_cases hw : w ∈ ball (0 : ℂ) s
    · simp [norm_canonicalFactor_eval_circle_eq_one hw hz]
    · simp [hw]
  have ho := (hf.analyticAt z).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (hn z hz)
  rw [D.log_norm_eq (sphere_subset_closedBall hz) ho hs, hsum,
    (hf.analyticAt z).meromorphicTrailingCoeffAt_of_ne_zero (hn z hz)]
  simp [hdiv]

/-- For a normalized entire function with no zeros on the boundary,
there is a holomorphic function on a neighborhood of the closed disk whose
real part agrees with the boundary log modulus and majorizes it in the disk.
Only nonzero input values need a finite pointwise logarithm. -/
theorem disk_majorant (hf : Differentiable ℂ f) (h0 : f 0 = 1) (hs : 0 < s)
    (hn : ∀ z ∈ sphere (0 : ℂ) s, f z ≠ 0) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (closedBall 0 s) ∧
      (∀ z ∈ closedBall (0 : ℂ) s, f z ≠ 0 → Real.log ‖f z‖ ≤ (h z).re) ∧
      ∀ z ∈ sphere (0 : ℂ) s, Real.log ‖f z‖ = (h z).re := by
  have ha : AnalyticOnNhd ℂ f (closedBall 0 s) := fun x _ => hf.analyticAt x
  have ho : meromorphicOrderAt f 0 = 0 :=
    (hf.analyticAt 0).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (by simp [h0])
  obtain ⟨g, D⟩ := ha.meromorphicOn.exists_ecanonicalDecomp
    ((ha.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall
      (isConnected_closedBall hs.le)).mp ⟨⟨0, mem_closedBall_self hs.le⟩,
        show meromorphicOrderAt f 0 ≠ ⊤ by simp [ho]⟩)
  have hg : HarmonicOnNhd (fun z => Real.log ‖g z‖) (closedBall (0 : ℂ) s) :=
    fun z hz => (D.analyticOnNhd z hz).harmonicAt_log_norm (D.ne_zero z hz)
  obtain ⟨ε, hε, hh⟩ := (isCompact_closedBall (0 : ℂ) s).exists_thickening_subset_open
    (isOpen_setOfPred_harmonicAt (fun z => Real.log ‖g z‖)) hg
  rw [thickening_closedBall hε hs.le] at hh
  obtain ⟨h, hha, hre⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq hh
  have hsub : closedBall (0 : ℂ) s ⊆ ball 0 (ε + s) :=
    closedBall_subset_ball (lt_add_of_pos_left _ hε)
  refine ⟨h, hha.mono hsub, ?_, ?_⟩
  · intro z hz hne
    rw [show (h z).re = Real.log ‖g z‖ from hre (hsub hz)]
    apply Real.log_le_log (norm_pos_iff.mpr hne)
    have hq : DifferentiableOn ℂ (fun w => f w / g w) (closure (closedBall 0 s)) := by
      rw [isClosed_closedBall.closure_eq]
      exact (ha.div D.analyticOnNhd D.ne_zero).differentiableOn
    have hb : ∀ w ∈ frontier (closedBall (0 : ℂ) s), ‖f w / g w‖ ≤ 1 := by
      intro w hw
      have hw' := frontier_closedBall_subset_sphere hw
      have hgw := norm_pos_iff.mpr (D.ne_zero w (sphere_subset_closedBall hw'))
      rw [norm_div, div_le_one hgw]
      exact ((Real.log_le_log_iff (norm_pos_iff.mpr (hn w hw')) hgw).mp
        (canonical_boundary hf hs hn D hw').ge)
    have hl := norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall
      hq.diffContOnCl hb (subset_closure hz)
    simpa only [norm_div, div_le_one (norm_pos_iff.mpr (D.ne_zero z hz))] using hl
  · intro z hz
    exact (canonical_boundary hf hs hn D hz).symm.trans
      (hre (hsub (sphere_subset_closedBall hz))).symm

end NeonLean.Comparison
