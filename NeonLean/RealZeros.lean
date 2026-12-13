module

public import NeonLean.Ray
public import NeonLean.ZeroFactor

@[expose] public section

/-! V5 §2. No cancellation at exceptional centers. The zero function is
treated separately from the assertion that all zeros are real. -/
namespace NeonLean

theorem entire_mul_ne_zero {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (nf : f ≠ 0) (ng : g ≠ 0) : f * g ≠ 0 := by
  intro e
  have ef := Complex.analyticOnNhd_univ_iff_differentiable.mpr hf
  have eg := Complex.analyticOnNhd_univ_iff_differentiable.mpr hg
  rcases ef.eq_zero_or_eq_zero_of_mul_eq_zero eg
    (fun z _ => congrFun e z) isPreconnected_univ with h | h
  · exact nf (funext fun z => h z trivial)
  · exact ng (funext fun z => h z trivial)

theorem reducedProduct_ne_zero {bs : List ℝ} (hb : ∀ b ∈ bs, 0 < b) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hn : f ≠ 0) (x : ℝ) : shiftedProduct bs 0 f x ≠ 0 := by
  induction bs with
  | nil =>
    intro e
    have := congrFun e 0
    simp [shiftedProduct] at this
  | cons b bs ih =>
    have hb' : 0 < b := hb b (by simp)
    have hi : Complex.I * (b : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hb'.ne')
    let p := fun w : ℂ => f (x + Complex.I * b * w)
    let q := fun w : ℂ => f (x - Complex.I * b * w)
    have dp : Differentiable ℂ p := by unfold p; fun_prop
    have dq : Differentiable ℂ q := by unfold q; fun_prop
    have np : p ≠ 0 := by
      intro e
      apply hn
      funext z
      have ez := congrFun e ((z - x) / (Complex.I * b))
      simpa [p, mul_div_cancel₀ _ hi] using ez
    have nq : q ≠ 0 := by
      intro e
      apply hn
      funext z
      have ez := congrFun e (((x : ℂ) - z) / (Complex.I * b))
      simpa [q, mul_div_cancel₀ _ hi] using ez
    have e : shiftedProduct (b :: bs) 0 f x = p * q * shiftedProduct bs 0 f x :=
      funext (shiftedProduct_cons b bs 0 f x)
    rw [e]
    exact entire_mul_ne_zero (dp.mul dq) (shiftedProduct_differentiable bs 0 hf x)
      (entire_mul_ne_zero dp dq np nq) (ih fun c hc => hb c (by simp [hc]))

theorem shiftedProduct_zero_of_factor {bs : List ℝ} {b : ℝ} (hb : b ∈ bs)
    {f : ℂ → ℂ} (r : ℕ) (x : ℝ) (w : ℂ) (h : f (x + Complex.I * b * w) = 0) :
    shiftedProduct bs r f x w = 0 := by
  induction bs with
  | nil => simp at hb
  | cons c bs ih =>
    rw [shiftedProduct_cons]
    rcases List.mem_cons.mp hb with hbc | hbs
    · subst c; rw [h, zero_mul, zero_mul]
    · rw [ih hbs, mul_zero]

theorem TestNonneg.real_zeros {bs : List ℝ} {r : ℕ} {f : ℂ → ℂ}
    (ht : TestNonneg bs r f) (hb : Admissible bs) (hf : IsRealEntire f)
    (hn : f ≠ 0) {z : ℂ} (hz : f z = 0) : z.im = 0 := by
  by_contra hi
  obtain ⟨b, hmem⟩ := List.exists_mem_of_ne_nil bs hb.1
  have hp := hb.2 b hmem
  let y := z.im / b
  have hy : y ≠ 0 := div_ne_zero hi hp.ne'
  have e : (z.re : ℂ) + Complex.I * b * (y : ℂ) = z := by
    rw [mul_assoc, ← Complex.ofReal_mul, show b * y = z.im by exact mul_div_cancel₀ _ hp.ne',
      mul_comm Complex.I, Complex.re_add_im]
  have hz' := shiftedProduct_zero_of_factor hmem (f := f) 0 z.re y (by rw [e]; exact hz)
  have hj := (testNonneg_iff_jet bs 0 f).mp (ht.remove_zeroFactor hf) z.re
  apply hj.nonzero_ray (shiftedProduct_differentiable bs 0 hf.1 z.re)
    (reducedProduct_ne_zero hb.2 hf.1 hn z.re) (abs_pos.mpr hy)
  rcases le_total 0 y with h | h
  · rwa [abs_of_nonneg h]
  · rw [abs_of_nonpos h, Complex.ofReal_neg, shiftedProduct_even bs 0 f z.re]
    exact hz'

end NeonLean
