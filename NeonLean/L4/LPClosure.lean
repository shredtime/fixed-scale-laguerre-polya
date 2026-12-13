module

public import NeonLean.L3

@[expose] public section

/-! Local uniform approximation in the disk definition of LP. -/
namespace NeonLean.L4
open Filter Topology Asymptotics
noncomputable section

/-- Disk-uniform approximation is stable under locally uniform limits,
with arbitrary nontrivial parameter filters. -/
theorem lp_of_limit {ι : Type*} {F : ι → ℂ → ℂ} {l : Filter ι} [l.NeBot] {f : ℂ → ℂ}
    (hf : ∀ n, InLP (F n)) (ht : TendstoLocallyUniformlyOn F f l Set.univ) : InLP f := by
  intro R ε hR hε
  have hu := tendstoLocallyUniformly_iff_forall_isCompact.mp
    (tendstoLocallyUniformlyOn_univ.mp ht) _ (isCompact_closedBall (0 : ℂ) R)
  obtain ⟨i, hi⟩ := (Metric.tendstoUniformlyOn_iff.mp hu _ (half_pos hε)).exists
  obtain ⟨p, hp, he⟩ := hf i R _ hR (half_pos hε)
  refine ⟨p, hp, fun z hz => ?_⟩
  have hi' := hi z (by simpa [Metric.mem_closedBall] using hz)
  rw [dist_eq_norm'] at hi'
  exact (norm_sub_le_norm_sub_add_norm_sub _ (F i z) _).trans_lt
    ((add_lt_add (he z hz) hi').trans_eq (add_halves _))

/-- The moving-argument version of the exponential limit. The logarithmic
remainder costs at most a constant times n times the square of the increment. -/
private theorem exp_limit {ι : Type*} {l : Filter ι} {n : ι → ℕ} {u : ι → ℂ} {a : ℂ}
    (hn : Tendsto n l atTop) (hu : Tendsto u l (𝓝 a)) :
    Tendsto (fun i => (1 + u i / (n i : ℂ)) ^ n i) l (𝓝 (Complex.exp a)) := by
  let g := fun i => u i / (n i : ℂ)
  have hni : Tendsto (fun i => (n i : ℂ)⁻¹) l (𝓝 0) := by
    simpa only [Function.comp_apply, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_zero]
      using (tendsto_inv_atTop_zero (𝕜 := ℝ) |>.comp (tendsto_natCast_atTop_atTop.comp hn)).ofReal
  have hg : Tendsto g l (𝓝 0) := by
    simpa only [g, div_eq_mul_inv, mul_zero] using hu.mul hni
  have hk : Tendsto (fun i => (n i : ℂ) * g i) l (𝓝 a) := by
    refine hu.congr' ?_
    filter_upwards [hn.eventually (eventually_ne_atTop 0)] with i hi
    exact (mul_div_cancel₀ (u i) (Nat.cast_ne_zero.mpr hi)).symm
  have hs : Tendsto (fun i => (n i : ℂ) * g i ^ 2) l (𝓝 0) := by
    simpa only [pow_two, mul_assoc, mul_zero] using hk.mul hg
  have herr : Tendsto (fun i => (n i : ℂ) * (Complex.log (1 + g i) - g i)) l (𝓝 0) :=
    ((isBigO_refl (fun i => (n i : ℂ)) l).mul
      (Complex.log_sub_self_isBigO.comp_tendsto hg)).trans_tendsto hs
  have hlog : Tendsto (fun i => (n i : ℂ) * Complex.log (1 + g i)) l (𝓝 a) := by
    simpa only [mul_sub, sub_add_cancel, zero_add] using herr.add hk
  refine (Complex.continuous_exp.continuousAt.tendsto.comp hlog).congr' ?_
  filter_upwards [hg.eventually_ne (show (0 : ℂ) ≠ -1 by simp)] with i hi
  have hne : 1 + g i ≠ 0 := fun h => hi (eq_neg_of_add_eq_zero_left (by rwa [add_comm]))
  rw [Function.comp_apply, Complex.exp_nat_mul, Complex.exp_log hne]

/-- Euler approximants converge locally uniformly, even with a continuous
prefactor. The product filter lets the evaluation point vary with n. -/
theorem exponential_approximation {P u : ℂ → ℂ} (hP : Continuous P) (hu : Continuous u) :
    TendstoLocallyUniformly
      (fun n : ℕ => fun z => P z * (1 + u z / (n : ℂ)) ^ n)
      (fun z => P z * Complex.exp (u z)) atTop := by
  apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
  intro z
  have hs : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
  have hp := (hP.tendsto z).comp hs
  have hv := (hu.tendsto z).comp hs
  have he := exp_limit (n := Prod.fst) tendsto_fst hv
  exact ((hp.mul ((Complex.continuous_exp.tendsto _).comp hv)).prodMk_nhds
    (hp.mul he)).mono_right (nhds_le_uniformity _)

end
end NeonLean.L4
