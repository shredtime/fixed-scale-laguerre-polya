module

public import Mathlib

@[expose] public section

/-! Locally bounded holomorphic families. A pointwise convergent subnet already
converges locally uniformly, by Cauchy's estimate and the mean value theorem.
The filter need not have a countable basis. -/
namespace NeonLean.L3

open Filter Metric
open scoped Topology

/-- A common local Lipschitz estimate on a smaller disk. -/
theorem local_oscillation {ι : Type*} {F : ι → ℂ → ℂ} {U : Set ℂ}
    (ho : IsOpen U) (hd : ∀ i, DifferentiableOn ℂ (F i) U)
    (hb : ∀ z ∈ U, ∃ r C : ℝ, 0 < r ∧ ∀ i, ∀ w ∈ ball z r, ‖F i w‖ ≤ C)
    {z : ℂ} (hz : z ∈ U) :
    ∃ r K : ℝ, 0 < r ∧ ball z r ⊆ U ∧
      ∀ i, ∀ w ∈ ball z r, dist (F i w) (F i z) ≤ K * dist w z := by
  obtain ⟨R, C, hR, hC⟩ := hb z hz
  obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  let r := min R s / 2
  have hr : 0 < r := half_pos (lt_min hR hs)
  have hrU : ball z r ⊆ U :=
    (ball_subset_ball ((half_lt_self (lt_min hR hs)).le.trans (min_le_right _ _))).trans hsub
  refine ⟨r, C / r, hr, hrU, ?_⟩
  intro i w hw
  rw [dist_eq_norm, dist_eq_norm]
  refine (convex_ball z r).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hd i).differentiableAt (ho.mem_nhds (hrU hu))) ?_ (mem_ball_self hr) hw
  intro u hu
  have hc : closedBall u r ⊆ ball z (min R s) := by
    refine closedBall_subset_ball' ?_
    have hh := mem_ball.mp hu
    unfold r at *
    linarith
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    ((hd i).diffContOnCl_ball (hc.trans ((ball_subset_ball (min_le_right _ _)).trans hsub)))
    (fun v hv => hC i v (ball_subset_ball (min_le_left _ _) (hc (sphere_subset_closedBall hv))))

/-- Upgrade pointwise convergence to locally uniform convergence on an open set. -/
theorem locallyUniform_of_pointwise {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → ℂ} {g : ℂ → ℂ} {U : Set ℂ}
    (ho : IsOpen U) (hd : ∀ i, DifferentiableOn ℂ (F i) U)
    (hb : ∀ z ∈ U, ∃ r C : ℝ, 0 < r ∧ ∀ i, ∀ w ∈ ball z r, ‖F i w‖ ≤ C)
    (ht : ∀ z ∈ U, Tendsto (fun i => F i z) l (𝓝 (g z))) :
    TendstoLocallyUniformlyOn F g l U := by
  refine Metric.tendstoLocallyUniformlyOn_iff.mpr ?_
  intro ε hε z hz
  obtain ⟨r, K, hr, hsub, hK⟩ := local_oscillation ho hd hb hz
  have hs : {w | K * dist w z < ε / 3} ∈ 𝓝 z := by
    have hc : Continuous fun w => K * dist w z := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds
      (gt_mem_nhds (by simpa using show 0 < ε / 3 by positivity))
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (inter_mem (ball_mem_nhds z hr) hs), ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (ht z hz) (ε / 3) (by positivity)] with i hi
  rintro w ⟨hw, hw'⟩
  change K * dist w z < ε / 3 at hw'
  have hg : dist (g w) (g z) ≤ K * dist w z :=
    le_of_tendsto ((ht w (hsub hw)).dist (ht z hz)) (Eventually.of_forall fun j => hK j w hw)
  apply (dist_triangle4 (g w) (g z) (F i z) (F i w)).trans_lt
  rw [dist_comm (g z), dist_comm (F i z) (F i w)]
  linarith only [hi, hg, hK i w hw, hw']

/-- Every such pointwise limit is holomorphic on the original open set. -/
theorem diff_of_pointwise {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → ℂ} {g : ℂ → ℂ} {U : Set ℂ}
    (ho : IsOpen U) (hd : ∀ i, DifferentiableOn ℂ (F i) U)
    (hb : ∀ z ∈ U, ∃ r C : ℝ, 0 < r ∧ ∀ i, ∀ w ∈ ball z r, ‖F i w‖ ≤ C)
    (ht : ∀ z ∈ U, Tendsto (fun i => F i z) l (𝓝 (g z))) :
    DifferentiableOn ℂ g U :=
  (locallyUniform_of_pointwise ho hd hb ht).differentiableOn (Eventually.of_forall hd) ho

end NeonLean.L3
