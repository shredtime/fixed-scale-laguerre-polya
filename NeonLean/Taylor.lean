module

public import NeonLean.Coefficients

@[expose] public section

/-! V5 (1.1). The entire Taylor expansion and the reality of the
coefficients hold independently of the nonnegativity test. -/
namespace NeonLean

open Filter Topology
open scoped ComplexConjugate

/-- The coefficient definition gives the full sum at every complex argument. -/
theorem shiftedProduct_hasSum (bs : List ℝ) (r : ℕ) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (x : ℝ) (w : ℂ) :
    HasSum (fun n : ℕ => cardonCoeff bs r f x n * w ^ (2 * n))
      (shiftedProduct bs r f x w) := by
  let g := shiftedProduct bs r f x
  let a := fun n : ℕ => iteratedDeriv n g 0 / (n.factorial : ℂ) * w ^ n
  have hs : HasSum a (g w) := by
    refine (Complex.hasSum_taylorSeries_of_entire
      (shiftedProduct_differentiable bs r hf x) 0 w).congr_fun ?_
    intro n
    simp only [a, g, sub_zero, smul_eq_mul, div_eq_mul_inv]
    ring
  have hi : Function.Injective (fun n : ℕ => 2 * n) := by
    intro i j hij
    change 2 * i = 2 * j at hij
    omega
  refine (hi.hasSum_iff (f := a) ?_).mpr hs
  intro n hn
  rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
  · exact (hn ⟨k, hk.symm⟩).elim
  · unfold a g
    rw [odd_deriv_zero (shiftedProduct_even bs r f x) ⟨k, hk⟩, zero_div, zero_mul]

/-- Reflection of an entire function that is real on the real axis. -/
theorem IsRealEntire.conj_apply {f : ℂ → ℂ} (hf : IsRealEntire f) (z : ℂ) :
    conj (f z) = f (conj z) := by
  have hd : Differentiable ℂ (conj ∘ f ∘ conj) :=
    fun _ => differentiableAt_conj_conj_iff.mpr (hf.1 _)
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · exact tendsto_nhdsWithin_of_tendsto_nhds Complex.continuous_ofReal.continuousAt
    · exact eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht =>
        Complex.ofReal_ne_zero.mpr ht)
  have he : conj ∘ f ∘ conj = f := by
    refine AnalyticOnNhd.eq_of_frequently_eq
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr hd)
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr hf.1) (ht.frequently ?_)
    refine (Eventually.of_forall fun x => ?_).frequently
    simp only [Function.comp_apply, Complex.conj_ofReal]
    exact Complex.conj_eq_iff_im.mpr (hf.2 x)
  simpa only [Function.comp_apply, starRingEnd_apply, star_star] using congrFun he (conj z)

/-- Reflection interchanges the two members of each shifted pair. -/
theorem shiftedProduct_conj (bs : List ℝ) (r : ℕ) {f : ℂ → ℂ}
    (hf : IsRealEntire f) (x : ℝ) (w : ℂ) :
    conj (shiftedProduct bs r f x w) = shiftedProduct bs r f x (conj w) := by
  induction bs with
  | nil => simp [shiftedProduct, hf.conj_apply]
  | cons b bs ih =>
    rw [shiftedProduct_cons, shiftedProduct_cons, map_mul, ih, map_mul,
      hf.conj_apply, hf.conj_apply]
    simp only [map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I,
      neg_mul, sub_neg_eq_add, ← sub_eq_add_neg]
    rw [mul_comm (f ((x : ℂ) - _))]

/-- Reality of every V5 coefficient follows from reflection alone. -/
theorem cardonCoeff_im (bs : List ℝ) (r : ℕ) {f : ℂ → ℂ}
    (hf : IsRealEntire f) (x : ℝ) (n : ℕ) :
    (cardonCoeff bs r f x n).im = 0 := by
  let g := shiftedProduct bs r f x
  have hd (k : ℕ) : conj ∘ iteratedDeriv k g ∘ conj = iteratedDeriv k g := by
    induction k with
    | zero =>
      rw [iteratedDeriv_zero]
      funext w
      simp [g, shiftedProduct_conj bs r hf x]
    | succ k ih => rw [iteratedDeriv_succ, ← deriv_conj_conj, ih]
  have hz : conj (iteratedDeriv (2 * n) g 0) = iteratedDeriv (2 * n) g 0 := by
    simpa only [Function.comp_apply, map_zero] using congrFun (hd (2 * n)) 0
  apply Complex.conj_eq_iff_im.mp
  unfold cardonCoeff
  rw [map_div₀, map_natCast, hz]

end NeonLean
