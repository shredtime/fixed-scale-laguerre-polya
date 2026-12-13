module

public import NeonLean.L3.Family
public import NeonLean.L3.RayLimit

@[expose] public section

/-! The second limit. The scale of the mesh goes to one. Uniform estimates
on every small disk allow the sampling points on the real ray to move.
Holomorphic uniqueness then gives the angular dependence without an ODE. -/
namespace NeonLean.L3
open Filter Metric
open scoped Topology
noncomputable section

/-- The internal totalized expression takes the value zero for the constant
one function. The analytic order statement can instead separate this case. -/
theorem unit_order : Comparison.logOrder (maxLog 1) = 0 := by
  unfold Comparison.logOrder
  refine (limsup_congr (v := fun _ : ℝ => (0 : EReal)) ?_).trans (limsup_const _)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  obtain ⟨w, _, _, he⟩ := maxLog_attained (f := 1) (differentiable_const _) rfl hR
  rw [← he]
  simp

theorem refine_mesh {bs : List ℝ} {Φ : ℝ → ℝ} {G : ℂ → ℂ} {ρ : ℝ}
    (hb : Admissible bs) (hpos : ∀ r, 0 < r → 0 < Φ r) (hmono : MonotoneOn Φ (Set.Ici 0))
    (ho : Comparison.logOrder Φ = (ρ : EReal)) (hc : Controlled Φ G)
    (horbit : ∀ r : ℝ, 2 ≤ r → Family bs Φ G (fun w => G (r * w)) (Φ r)) :
    ∃ A : ℝ, Inequalities bs (fun w => w ^ (ρ : ℂ) * (A : ℂ)) 1 := by
  let d (n : ℕ) := 1 + 1 / ((n : ℝ) + 1)
  have hd (n) : 1 < d n := lt_add_of_pos_right _ (by positivity)
  have hd1 : Tendsto d atTop (𝓝 1) := by
    have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [add_zero] using ht.const_add 1
  choose F hf he using fun n => mesh hb hpos hmono ho (hd n) hc horbit
  have hn := Family.normal hc hf
  have hu (z) (hz : z ∈ right) : ∃ C : ℝ, ∀ n, ‖F n z‖ ≤ C := by
    obtain ⟨ε, C, hp, hC⟩ := hn z hz
    exact ⟨C, fun n => hC n z (mem_ball_self hp)⟩
  obtain ⟨g, ht⟩ := extract hu
  have hg := Family.limit hb hc hf ht
  have hlu := locallyUniform_of_pointwise right_open (fun i => (hf i).holo) hn ht
  have hformula := ray_limit tail_le hd hd1 he hg.holo hlu
  have hreal : ((g 1).re : ℂ) = g 1 := Complex.ext rfl hg.real_one.symm
  refine ⟨(g 1).re, Inequalities.limit (l := tail) hb (fun n => (hf n).tests) ?_⟩
  intro w hw
  rw [hreal, ← hformula w hw]
  exact ht w hw

theorem mass_formula {bs : List ℝ} {ρ A : ℝ} (hb : Admissible bs)
    (h : Inequalities bs (fun w => w ^ (ρ : ℂ) * (A : ℂ)) 1) :
    0 < A ∧ 2 * (bs.map (fun b => b ^ ρ)).sum * A = 1 := by
  have hm := h.mass
  have he : (bs.map (fun b : ℝ => ((b : ℂ) ^ (ρ : ℂ) * (A : ℂ)).re)) =
      bs.map (fun b => b ^ ρ * A) := by
    refine List.map_congr_left (fun b hmem => ?_)
    rw [← Complex.ofReal_cpow (hb.2 b hmem).le, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [he, List.sum_map_mul_right, ← mul_assoc] at hm
  refine ⟨?_, hm⟩
  have hnn : 0 ≤ (bs.map (fun b => b ^ ρ)).sum := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨b, hmem, rfl⟩ := List.mem_map.mp hx
    exact (Real.rpow_pos_of_pos (hb.2 _ hmem) _).le
  exact pos_of_mul_pos_right (hm.symm ▸ zero_lt_one : 0 < 2 * _ * A) (by positivity)

/-- The exact power model at the actual order of every nonconstant even test.
No lower cutoff on the order and no prior growth estimate are required. -/
theorem homogenize {bs : List ℝ} {f : ℂ → ℂ} (h : Recurrence.EvenTest bs f)
    (hne : f ≠ 1) :
    ∃ ρ A : ℝ, Comparison.logOrder (maxLog f) = (ρ : EReal) ∧ 0 ≤ ρ ∧ 0 < A ∧
      2 * (bs.map (fun b => b ^ ρ)).sum * A = 1 ∧
      Inequalities bs (fun w => w ^ (ρ : ℂ) * (A : ℂ)) 1 := by
  let ρ := (Comparison.logOrder (maxLog f)).toReal
  have hfin : 0 ≤ Comparison.logOrder (maxLog f) ∧ Comparison.logOrder (maxLog f) < ⊤ :=
    h.finite_order hne
  have he : Comparison.logOrder (maxLog f) = (ρ : EReal) :=
    (EReal.coe_toReal hfin.2.ne ((show (⊥ : EReal) < 0 by simp).trans_le hfin.1).ne').symm
  have hp : 0 ≤ ρ := EReal.coe_nonneg.mp (hfin.1.trans_eq he)
  obtain ⟨G, hd, hre, him⟩ := exists_lift h
  have hc : Controlled (axisGrowth bs f) G := lift_bound h hne hd hre him
  have hmono : MonotoneOn (axisGrowth bs f) (Set.Ici 0) :=
    (h.test.axis_properties h.entire h.normalized).2.2.1
  obtain ⟨A, ha⟩ := refine_mesh h.admissible (fun _ hr => h.axis_pos hne hr) hmono
    ((h.axis_order_eq hne).trans he) hc (orbit_family h hd hre him)
  obtain ⟨hA, hm⟩ := mass_formula h.admissible ha
  exact ⟨ρ, A, he, hp, hA, hm, ha⟩

end
end NeonLean.L3
