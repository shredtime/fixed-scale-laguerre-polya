module

public import NeonLean.LimitTransfer

/-! V5 §2. Removing a zero root of even multiplicity, including at a zero of f. -/

@[expose] public section

namespace NeonLean

open Filter Topology
noncomputable section

theorem shiftedProduct_joint_continuous {f : ℂ → ℂ} (hf : Continuous f)
    (bs : List ℝ) (r : ℕ) :
    Continuous (fun p : ℝ × ℂ => shiftedProduct bs r f p.1 p.2) := by
  induction bs with
  | nil =>
    simp only [shiftedProduct, List.map_nil, List.prod_nil, mul_one]
    fun_prop
  | cons b bs ih =>
    simp only [shiftedProduct_cons]
    exact Continuous.mul (by fun_prop) ih

/-- Local uniform convergence in the shift variable as the real center moves
implies continuity of each Taylor coefficient, including at a root of f. -/
theorem cardonCoeff_continuous {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (bs : List ℝ) (r k : ℕ) : Continuous (fun x : ℝ => cardonCoeff bs r f x k) := by
  let g : C(ℝ × ℂ, ℂ) := ⟨_, shiftedProduct_joint_continuous hf.continuous bs r⟩
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have h : TendstoLocallyUniformly (shiftedProduct bs r f) (shiftedProduct bs r f x) (𝓝 x) :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp (g.curry.continuous.tendsto x)
  have hd := iteratedDeriv_locallyUniformly h (shiftedProduct_differentiable bs r hf) (2 * k)
  exact ((tendstoLocallyUniformlyOn_univ.mpr hd).tendsto_at
    (Set.mem_univ (0 : ℂ))).div_const (Nat.factorial (2 * k) : ℂ)

theorem cardonCoeff_zeroFactor (bs : List ℝ) (r : ℕ) (f : ℂ → ℂ) (x : ℝ) (n : ℕ) :
    cardonCoeff bs r f x n = f x ^ (2 * r) * cardonCoeff bs 0 f x n := by
  unfold cardonCoeff
  rw [shiftedProduct_zeroFactor bs r, iteratedDeriv_const_mul_field, mul_div_assoc]

/-- Cancellation is valid only at centers where f does not vanish. -/
theorem TestNonneg.reduced_at {bs : List ℝ} {r : ℕ} {f : ℂ → ℂ}
    (ht : TestNonneg bs r f) (hf : IsRealEntire f) {x : ℝ} (hx : f x ≠ 0) (n : ℕ) :
    0 ≤ (cardonCoeff bs 0 f x n).re ∧ (cardonCoeff bs 0 f x n).im = 0 := by
  have hreal : ((f x).re : ℂ) = f x := Complex.ext rfl (hf.2 x).symm
  have hn : (f x).re ≠ 0 := fun hz => hx (by rw [← hreal, hz, Complex.ofReal_zero])
  have hp : 0 < (f x).re ^ (2 * r) := by
    rw [pow_mul]
    exact pow_pos (sq_pos_of_ne_zero hn) _
  have hpow : f x ^ (2 * r) = (((f x).re ^ (2 * r) : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, hreal]
  have h := ht x n
  rw [cardonCoeff_zeroFactor, hpow] at h
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero] at h
  exact ⟨nonneg_of_mul_nonneg_right h.1 hp, (mul_eq_zero.mp h.2).resolve_left hp.ne'⟩

/-- Nonzero entire functions have isolated zeros, also along the real axis. -/
theorem eventually_real_nonzero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hn : f ≠ 0) (x : ℝ) :
    ∀ᶠ y : ℝ in 𝓝[≠] x, f y ≠ 0 := by
  have h : ∀ᶠ z in 𝓝[≠] (x : ℂ), f z ≠ 0 := by
    apply (hf.analyticAt x).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro he
    exact hn ((Complex.analyticOnNhd_univ_iff_differentiable.mpr hf).eq_of_eventuallyEq
      analyticOnNhd_const he)
  have hcoe : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝[≠] x) (𝓝[≠] (x : ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun y hy => by
      simpa using hy
  exact hcoe.eventually h

/-- When f is identically zero, the product is the constant 0, or 1 when
the scale list and the multiplicity are both empty. -/
theorem testNonneg_zero (bs : List ℝ) (r : ℕ) : TestNonneg bs r 0 := by
  intro x n
  have hc : shiftedProduct bs r 0 x = (fun _ : ℂ => if bs = [] ∧ r = 0 then 1 else 0) := by
    funext w
    cases bs <;> cases r <;> simp [shiftedProduct]
  unfold cardonCoeff
  rw [hc, iteratedDeriv_const]
  cases n <;> simp
  split <;> simp

/-- Complete reduction to the product with no zero-root factor. Values at
excluded centers follow from limits, never by dividing by zero. -/
theorem TestNonneg.remove_zeroFactor {bs : List ℝ} {r : ℕ} {f : ℂ → ℂ}
    (ht : TestNonneg bs r f) (hf : IsRealEntire f) : TestNonneg bs 0 f := by
  by_cases hn : f = 0
  · subst f
    exact testNonneg_zero bs 0
  intro x n
  have h := (eventually_real_nonzero hf.1 hn x).mono fun _ hy => ht.reduced_at hf hy n
  have hc := (cardonCoeff_continuous hf.1 bs 0 n).continuousWithinAt (x := x) (s := {x}ᶜ)
  constructor
  · exact ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hc)
      (h.mono fun _ hy => hy.1)
  · exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hc)
      (tendsto_const_nhds.congr' (h.mono fun _ hy => hy.2.symm))

/-- Restoring an even zero multiplicity only multiplies each real coefficient
by a nonnegative number, including at a zero of f. -/
theorem testNonneg_zeroFactor_iff (bs : List ℝ) (r : ℕ) {f : ℂ → ℂ}
    (hf : IsRealEntire f) : TestNonneg bs r f ↔ TestNonneg bs 0 f := by
  refine ⟨fun ht => ht.remove_zeroFactor hf, ?_⟩
  intro ht x n
  have hreal : ((f x).re : ℂ) = f x := Complex.ext rfl (hf.2 x).symm
  have hpow : f x ^ (2 * r) = (((f x).re ^ (2 * r) : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, hreal]
  rw [cardonCoeff_zeroFactor, hpow]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    (ht x n).2, zero_mul, mul_zero, sub_zero, add_zero, and_true]
  rw [pow_mul]
  exact mul_nonneg (pow_nonneg (sq_nonneg _) _) (ht x n).1

end
end NeonLean
