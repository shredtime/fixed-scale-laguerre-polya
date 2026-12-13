module

public import NeonLean.L4.Curvature
public import NeonLean.L4.Basic

@[expose] public section

/-! The inverse-square series over the signed zeros. The finite cutoff sets
exhaust the support of the summands, even though they do not exhaust ℝ. -/
namespace NeonLean.L4.Cutoff
open Filter Topology
noncomputable section

variable {f : ℂ → ℂ} (a : Cutoff f)

/-- Away from the zero set the assigned multiplicity vanishes. -/
theorem multiplicity_zero (hf : IsRealEntire f) {t : ℝ} (ht : f t ≠ 0) : a.m t = 0 := by
  have h := (hf.1.analyticAt (t : ℂ)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr ht
  simp [a.mult, h]

/-- Any prescribed finite set can be added to every sufficiently large cutoff
without changing the sum. Its nonzero summands are already present. -/
private theorem invSum_union (hf : IsRealEntire f) (x : ℝ) (s : Finset ℝ) :
    ∀ᶠ n in atTop, a.invSum n x =
      ∑ t ∈ s ∪ a.F n, (a.m t : ℝ) / (t - x)^2 := by
  have he : ∀ᶠ n in atTop, ∀ t ∈ s, |t| ≤ rad n :=
    (eventually_all_finset s).mpr fun t _ => rad_top.eventually (eventually_ge_atTop |t|)
  filter_upwards [he] with n hn
  apply Finset.sum_subset Finset.subset_union_right
  intro t ht htf
  have hm := (Finset.mem_union.mp ht).resolve_right htf
  have hne : f t ≠ 0 := fun h => htf ((a.mem n t).mpr ⟨h, hn t hm⟩)
  simp [a.multiplicity_zero hf hne]

/-- Convergence of finite cutoff sums to the unconditional sum over ℝ. -/
theorem invSum_limit (hf : IsRealEntire f) (x : ℝ)
    (hs : Summable (fun t : ℝ => (a.m t : ℝ) / (t - x)^2)) :
    Tendsto (fun n => a.invSum n x) atTop (𝓝 (∑' t : ℝ, (a.m t : ℝ) / (t - x)^2)) := by
  have h : Tendsto (fun s : Finset ℝ => ∑ t ∈ s, (a.m t : ℝ) / (t - x)^2)
      atTop (𝓝 (∑' t : ℝ, (a.m t : ℝ) / (t - x)^2)) := hs.hasSum
  intro U hU
  obtain ⟨s, hs'⟩ := eventually_atTop.mp (h.eventually hU)
  change ∀ᶠ n in atTop, a.invSum n x ∈ U
  filter_upwards [a.invSum_union hf x s] with n hn
  rw [hn]
  exact hs' _ Finset.subset_union_left

/-- The cutoff sign forces summability, an exact bound, and the full
curvature limit at any fixed eligible center. -/
theorem squares (hf : IsRealEntire f) (x : ℝ) (hx : f x ≠ 0)
    (hs : ∀ᶠ n in atTop, a.D n x ≤ 0) :
    Summable (fun t : ℝ => (a.m t : ℝ) / (t - x)^2) ∧
    (deriv (logDeriv f) (x : ℂ)).re + (∑' t : ℝ, (a.m t : ℝ) / (t - x)^2) ≤ 0 ∧
    Tendsto (fun n => a.D n x) atTop
      (𝓝 ((deriv (logDeriv f) (x : ℂ)).re + ∑' t : ℝ, (a.m t : ℝ) / (t - x)^2)) := by
  let c := (deriv (logDeriv f) (x : ℂ)).re
  have he : ∀ᶠ n in atTop, a.D n x = c + a.invSum n x := by
    filter_upwards [rad_top.eventually (eventually_gt_atTop |x|)] with n hn
    exact a.curvature hf n x hx hn
  have hsum : Summable (fun t : ℝ => (a.m t : ℝ) / (t - x)^2) := by
    apply summable_of_sum_le (c := -c)
    · intro t
      exact div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    intro s
    obtain ⟨n, hn, hns, hu⟩ := (he.and (hs.and (a.invSum_union hf x s))).exists
    calc
      ∑ t ∈ s, (a.m t : ℝ) / (t - x)^2 ≤
          ∑ t ∈ s ∪ a.F n, (a.m t : ℝ) / (t - x)^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          (fun _ _ _ => div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      _ = a.invSum n x := hu.symm
      _ ≤ -c := by linarith only [hn, hns]
  have ht := ((tendsto_const_nhds (x := c)).add
    (a.invSum_limit hf x hsum)).congr' (EventuallyEq.symm he)
  exact ⟨hsum, le_of_tendsto ht hs, ht⟩

end
end NeonLean.L4.Cutoff
