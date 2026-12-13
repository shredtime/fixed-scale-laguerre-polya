module

public import Mathlib

@[expose] public section

/-! A common boundary avoiding all zeros of a finite family of dilates. -/
namespace NeonLean.Comparison
open Filter Metric

/-- Every dilate is nonzero at zero, hence its zeros form a finite set in
the closed disk. Avoid the finitely many radii of all these points at once. -/
theorem comparison_circle {bs : List ℝ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h0 : f 0 = 1) {R : ℝ} (hR : 0 < R) :
    ∃ s : ℝ, 3*R/2 < s ∧ s < 2*R ∧
      ∀ z ∈ sphere (0 : ℂ) s, ∀ b ∈ bs, f ((b : ℂ)*z) ≠ 0 := by
  let K := closedBall (0 : ℂ) (2*R)
  have hk : IsCompact K := isCompact_closedBall _ _
  have hev : ∀ᶠ z in codiscreteWithin K, ∀ b ∈ bs, f ((b : ℂ)*z) ≠ 0 := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      have ha : AnalyticOnNhd ℂ (fun z => f ((b : ℂ)*z)) K :=
        fun w _ => (hf.comp (differentiable_const _ |>.mul differentiable_id)).analyticAt w
      have hn := (ha.eqOn_zero_or_eventually_ne_zero_of_preconnected
        (convex_closedBall (0 : ℂ) (2*R)).isPreconnected).resolve_left (by
          intro h
          have h' := h (show (0 : ℂ) ∈ K from mem_closedBall_self (by positivity))
          simp [h0] at h')
      filter_upwards [hn, ih] with z hz hi
      simpa only [List.forall_mem_cons] using And.intro hz hi
  have hfin := hk.finite_sdiff_of_mem_codiscreteWithin hev
  obtain ⟨s, ⟨hl, hu⟩, hs⟩ := (Set.Ioo_infinite (show 3*R/2 < 2*R by linarith))
    |>.exists_notMem_finite (hfin.image (fun z => ‖z‖))
  refine ⟨s, hl, hu, ?_⟩
  intro z hz
  have he := mem_sphere_zero_iff_norm.mp hz
  by_contra hn
  exact hs ⟨z, ⟨mem_closedBall_zero_iff.mpr (he.trans_le hu.le), hn⟩, he⟩

end NeonLean.Comparison
