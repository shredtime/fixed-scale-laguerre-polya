module

public import NeonLean.L4.Pair
public import NeonLean.L4.Basic

@[expose] public section

/-! Approximation of the centered pair by finite real-rooted products
times a quadratic exponential. The proof multiplies by the exponential
of the negative logarithmic error and never divides out a moving zero. -/
namespace NeonLean.L4.Cutoff
open Metric Filter
open scoped Topology
noncomputable section

variable {f : ℂ → ℂ} (a : Cutoff f)

/-- Convergence on the entire plane follows from the expanding-disk
logarithms. Compact sets may contain zeros, including the center's shifts. -/
theorem pair_limit (h0 : f 0 = 1) (x : ℝ) (hx : f x ≠ 0)
    (he : TendstoLocallyUniformlyOn
      (fun n z => a.H n x z - (a.D n x : ℂ) * z ^ 2) (fun _ => 0) atTop Set.univ) :
    TendstoLocallyUniformlyOn
      (fun n z => (∏ t ∈ a.F n, (1 - z ^ 2 / ((t : ℂ) - x) ^ 2) ^ (a.m t)) *
        Complex.exp (↑(a.D n x) * z ^ 2)) (normalizedPair f x) atTop Set.univ := by
  have hf : Continuous f := by
    have hK := (a.entire 0).continuous
    have hQ : Continuous (Q (a.F 0) a.m) := by unfold Q; fun_prop
    exact (hQ.mul hK).congr (fun z => (a.fac 0 z).symm)
  have hc : Continuous (normalizedPair f x) := by unfold normalizedPair; fun_prop
  apply tendstoLocallyUniformlyOn_univ.mpr
  apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
  intro z
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 z
  have hs : Tendsto Prod.snd l (𝓝 z) := tendsto_snd
  have hn : Tendsto Prod.fst l atTop := tendsto_fst
  have ht : Tendsto (fun p : ℕ × ℂ => a.H p.1 x p.2 - (a.D p.1 x : ℂ) * p.2 ^ 2)
      l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨U, hU, hu⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp he ε hε z (Set.mem_univ _)
    rw [nhdsWithin_univ] at hU
    filter_upwards [hn.eventually hu, hs.eventually hU] with p hp h
    rw [dist_comm]
    exact hp p.2 h
  have hp := (hc.tendsto z).comp hs
  have hlim := hp.mul ((Complex.continuous_exp.tendsto _).comp ht.neg)
  rw [neg_zero, Complex.exp_zero, mul_one] at hlim
  refine (hp.prodMk_nhds ?_).mono_right (nhds_le_uniformity _)
  refine hlim.congr' ?_
  filter_upwards [hn.eventually (half_top.eventually (eventually_gt_atTop |x|)),
    hn.eventually (half_top.eventually (eventually_gt_atTop (‖z‖ + 1))),
    hs.norm.eventually (gt_mem_nhds (lt_add_of_pos_right ‖z‖ zero_lt_one))] with p hxr hzr hz
  have hw : p.2 ∈ ball (0 : ℂ) (rad p.1 / 2) := mem_ball_zero_iff.mpr (lt_trans hz hzr)
  simp only [Function.comp_apply]
  rw [a.pair_fac h0 p.1 x hx, a.exp_pair p.1 x hxr _ hw, mul_comm (Complex.exp _),
    mul_assoc, ← Complex.exp_add, neg_sub, add_sub_cancel]

end
end NeonLean.L4.Cutoff
