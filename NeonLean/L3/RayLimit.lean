module

public import Mathlib

@[expose] public section

/-! Identifying the angular profile directly from geometric scaling on one ray. -/
namespace NeonLean.L3
open Filter
open scoped Topology

private theorem ray_grid {ρ d : ℝ} (hd : 0 < d) {f : ℂ → ℂ}
    (he : ∀ w : ℂ, 0 < w.re → f (↑d * w) = (↑(d ^ ρ) : ℂ) * f w) (k : ℕ) :
    f (↑(d ^ k : ℝ)) = (↑((d ^ k) ^ ρ : ℝ) : ℂ) * f 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : 0 < (↑(d ^ k : ℝ) : ℂ).re := pow_pos hd k
    rw [pow_succ', Complex.ofReal_mul, he _ hk, ih, Real.mul_rpow hd.le (pow_nonneg hd.le _),
      Complex.ofReal_mul, mul_assoc]

/-- An eigenfunction for each mesh need not be homogeneous at intermediate scales.
In a locally uniform holomorphic limit, powers of the mesh approximate every
point of the ray [1,∞). The identity theorem determines the entire right half-plane. -/
theorem ray_limit {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {ρ : ℝ} {d : ℕ → ℝ}
    (hd : ∀ n, 1 < d n) (hd1 : Tendsto d atTop (𝓝 1)) {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ}
    (he : ∀ n, ∀ w : ℂ, 0 < w.re → F n (↑(d n) * w) = (↑((d n) ^ ρ) : ℂ) * F n w)
    (hg : DifferentiableOn ℂ G {w : ℂ | 0 < w.re})
    (ht : TendstoLocallyUniformlyOn F G l {w : ℂ | 0 < w.re}) :
    ∀ w : ℂ, 0 < w.re → G w = (w ^ (ρ : ℂ)) * G 1 := by
  have hone : (1 : ℂ) ∈ {w : ℂ | 0 < w.re} := by simp
  have hray (y : ℝ) (hy : 1 ≤ y) : G ↑y = (↑y : ℂ) ^ (ρ : ℂ) * G 1 := by
    have hy' := zero_lt_one.trans_le hy
    choose k hlo hhi using fun n => exists_nat_pow_near hy (hd n)
    let r (n : ℕ) := d n ^ k n
    have hdiv : Tendsto (fun n => y / d n) l (𝓝 y) := by
      simpa only [Pi.div_def, div_one] using
        (tendsto_const_nhds (x := y)).div (hd1.mono_left hl) one_ne_zero
    have hr : Tendsto r l (𝓝 y) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hdiv tendsto_const_nhds ?_ hlo
      intro n
      apply (div_le_iff₀ (zero_lt_one.trans (hd n))).mpr
      simpa only [pow_succ] using (hhi n).le
    have hys : (↑y : ℂ) ∈ {w : ℂ | 0 < w.re} := hy'
    have hr' : Tendsto (fun n => (↑(r n) : ℂ)) l (𝓝[{w : ℂ | 0 < w.re}] ↑y) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousAt.tendsto.comp hr, ?_⟩
      exact Eventually.of_forall fun n => pow_pos (zero_lt_one.trans (hd n)) _
    have hleft := ht.tendsto_comp (hg.continuousOn _ hys) hys hr'
    have hright : Tendsto (fun n => (↑(r n ^ ρ) : ℂ) * F n 1) l (𝓝 ((↑(y ^ ρ) : ℂ) * G 1)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (hr.rpow_const (Or.inl hy'.ne'))).mul (ht.tendsto_at hone)
    rw [← Complex.ofReal_cpow hy'.le]
    exact tendsto_nhds_unique hleft (hright.congr (fun n =>
      (ray_grid (zero_lt_one.trans (hd n)) (he n) (k n)).symm))
  have ha : AnalyticOnNhd ℂ (fun w : ℂ => w ^ (ρ : ℂ) * G 1) {w : ℂ | 0 < w.re} := by
    intro w hw
    exact (analyticAt_id.cpow analyticAt_const
      (Complex.mem_slitPlane_iff.mpr (Or.inl hw))).mul analyticAt_const
  have hseq : Tendsto (fun n => (↑(d n) : ℂ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Complex.ofReal_one] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hd1
  have heq := (hg.analyticOnNhd (Complex.isOpen_re_gt 0)).eqOn_of_preconnected_of_mem_closure
    ha (convex_halfSpace_re_gt 0).isPreconnected hone (mem_closure_of_tendsto hseq
      (Eventually.of_forall fun n => ⟨hray _ (hd n).le, Complex.ofReal_ne_one.mpr (hd n).ne'⟩))
  exact fun _ hw => heq hw

end NeonLean.L3
