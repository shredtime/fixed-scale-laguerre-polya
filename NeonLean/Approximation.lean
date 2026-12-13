module

public import NeonLean.Statement

/-! V5 §1. Disk approximation and locally uniform polynomial limits on ℂ. -/

@[expose] public section

namespace NeonLean

open Filter Topology
noncomputable section

/-- One sequence suffices simultaneously for all compact sets.
The approximant at step n works on the disk of radius n+1 with error 1/(n+1). -/
theorem inLP_iff_locallyUniformly {f : ℂ → ℂ} :
    InLP f ↔ ∃ p : ℕ → Polynomial ℝ, (∀ n, IsRealRooted (p n)) ∧
      TendstoLocallyUniformly (fun n => evalComplex (p n)) f atTop := by
  constructor
  · intro hf
    choose p hp herror using
      fun n : ℕ => hf (n + 1) (1 / ((n : ℝ) + 1)) (by positivity) (by positivity)
    refine ⟨p, hp, tendstoLocallyUniformly_iff_forall_isCompact.mpr ?_⟩
    intro K hK
    obtain ⟨R, _, hR⟩ := hK.isBounded.exists_pos_norm_le
    refine Metric.tendstoUniformlyOn_iff.mpr ?_
    intro ε hε
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R),
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)]
      with n hn hsmall
    intro z hz
    rw [dist_eq_norm']
    exact (herror n z ((hR z hz).trans (hn.trans (le_add_of_nonneg_right zero_le_one)))).trans
      hsmall
  · rintro ⟨p, hp, hlim⟩ R ε _ hε
    have hK := tendstoLocallyUniformly_iff_forall_isCompact.mp hlim _
      (isCompact_closedBall (0 : ℂ) R)
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hK ε hε).exists
    refine ⟨p n, hp n, fun z hz => ?_⟩
    rw [← dist_eq_norm']
    exact hn z (by simpa [Metric.mem_closedBall] using hz)

/-- Zero lies in LP although every approximating polynomial must be nonzero. -/
theorem inLP_zero : InLP (fun _ => 0) := by
  intro R ε _ hε
  have he : 0 < ε / 2 := half_pos hε
  refine ⟨Polynomial.C (ε / 2), ⟨by simp [he.ne'], ?_⟩, ?_⟩
  · intro z hz
    simp [evalComplex, hε.ne'] at hz
  · intro z _
    simpa [evalComplex, abs_of_pos hε] using half_lt_self hε

/-- A nonzero real polynomial with only real zeros is its own approximant. -/
theorem IsRealRooted.inLP {p : Polynomial ℝ} (hp : IsRealRooted p) : InLP (evalComplex p) := by
  intro R ε _ hε
  exact ⟨p, hp, fun _ _ => by simpa using hε⟩

theorem evalComplex_isRealEntire (p : Polynomial ℝ) : IsRealEntire (evalComplex p) := by
  refine ⟨p.differentiable_aeval, ?_⟩
  intro x
  change (p.eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ x)).im = 0
  rw [Polynomial.eval₂_at_apply]
  exact Complex.ofReal_im _

/-- The approximation predicate itself enforces entire regularity and reality. -/
theorem InLP.isRealEntire {f : ℂ → ℂ} (hf : InLP f) : IsRealEntire f := by
  obtain ⟨p, _, hlim⟩ := inLP_iff_locallyUniformly.mp hf
  have h := tendstoLocallyUniformlyOn_univ.mpr hlim
  constructor
  · apply differentiableOn_univ.mp
    exact h.differentiableOn
      (.of_forall fun n => (evalComplex_isRealEntire (p n)).1.differentiableOn) isOpen_univ
  · intro x
    have hi := Complex.continuous_im.continuousAt.tendsto.comp
      (h.tendsto_at (Set.mem_univ (x : ℂ)))
    exact tendsto_nhds_unique hi
      (tendsto_const_nhds.congr' (.of_forall fun n => ((evalComplex_isRealEntire (p n)).2 x).symm))

end
end NeonLean
