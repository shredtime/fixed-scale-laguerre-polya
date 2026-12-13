module

public import NeonLean.Products

@[expose] public section

/-! The even Taylor test, expressed using all derivatives for the product rule.
The scoped order on ℂ requires equality of imaginary parts. -/
namespace NeonLean
open scoped ComplexOrder

def PositiveJet (g : ℂ → ℂ) : Prop := ∀ n : ℕ, 0 ≤ iteratedDeriv n g (0 : ℂ)

theorem positiveJet_const {c : ℂ} (hc : 0 ≤ c) : PositiveJet (fun _ => c) := by
  intro n
  rw [iteratedDeriv_const]
  split <;> simp [hc]

theorem PositiveJet.mul {g h : ℂ → ℂ} (hg : PositiveJet g) (hh : PositiveJet h)
    (dg : Differentiable ℂ g) (dh : Differentiable ℂ h) : PositiveJet (g * h) := by
  intro n
  rw [iteratedDeriv_mul dg.contDiff.contDiffAt dh.contDiff.contDiffAt]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hg i)) (hh (n - i))

theorem PositiveJet.scale {g : ℂ → ℂ} (hg : PositiveJet g)
    (dg : Differentiable ℂ g) {c : ℝ} (hc : 0 ≤ c) :
    PositiveJet (fun w => g ((c : ℂ) * w)) := by
  intro n
  simp only [iteratedDeriv_comp_const_mul dg.contDiff, mul_zero]
  exact mul_nonneg (pow_nonneg (Complex.zero_le_real.mpr hc) _) (hg n)

theorem odd_deriv_zero {g : ℂ → ℂ} (he : Function.Even g) {n : ℕ} (hn : Odd n) :
    iteratedDeriv n g 0 = 0 := by
  have e := iteratedDeriv_comp_neg n g 0
  rw [show (fun z => g (-z)) = g from funext he, neg_zero, hn.neg_one_pow,
    smul_eq_mul, neg_one_mul] at e
  linear_combination e / 2

theorem factorial_div_nonneg_iff (z : ℂ) (n : ℕ) :
    0 ≤ z / (n.factorial : ℂ) ↔ 0 ≤ z := by
  constructor
  · intro h
    have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    simpa only [div_mul_cancel₀ z hn] using mul_nonneg h (Nat.cast_nonneg n.factorial)
  · intro h
    rw [div_eq_mul_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact mul_nonneg h (Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg _)))

theorem testNonneg_iff_jet (bs : List ℝ) (r : ℕ) (f : ℂ → ℂ) :
    TestNonneg bs r f ↔ ∀ x : ℝ, PositiveJet (shiftedProduct bs r f x) := by
  constructor
  · intro h x n
    rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
    · subst n
      apply (factorial_div_nonneg_iff _ _).mp
      exact Complex.nonneg_iff.mpr ⟨(h x k).1, (h x k).2.symm⟩
    · rw [odd_deriv_zero (shiftedProduct_even bs r f x) ⟨k, hk⟩]
  · intro h x n
    have hc : 0 ≤ cardonCoeff bs r f x n :=
      (factorial_div_nonneg_iff _ _).mpr (h x (2*n))
    exact ⟨(Complex.nonneg_iff.mp hc).1, (Complex.nonneg_iff.mp hc).2.symm⟩

theorem TestNonneg.mul {bs : List ℝ} {r : ℕ} {f g : ℂ → ℂ}
    (hf : TestNonneg bs r f) (hg : TestNonneg bs r g)
    (df : Differentiable ℂ f) (dg : Differentiable ℂ g) : TestNonneg bs r (f * g) := by
  rw [testNonneg_iff_jet] at *
  intro x
  rw [shiftedProduct_mul]
  exact (hf x).mul (hg x) (shiftedProduct_differentiable bs r df x)
    (shiftedProduct_differentiable bs r dg x)

theorem TestNonneg.symmProduct {bs : List ℝ} {r : ℕ} {f : ℂ → ℂ}
    (hf : TestNonneg bs r f) (df : Differentiable ℂ f) :
    TestNonneg bs r (fun z => f z * f (-z)) := by
  rw [testNonneg_iff_jet] at *
  intro x
  rw [shiftedProduct_symm]
  exact (hf x).mul (hf (-x)) (shiftedProduct_differentiable bs r df x)
    (shiftedProduct_differentiable bs r df (-x))

end NeonLean
