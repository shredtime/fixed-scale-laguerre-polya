module

public import NeonLean.Coefficients
public import NeonLean.AlgebraChecks

@[expose] public section

/-!
# Necessity for real-rooted polynomials

V5, §1, (1.3). Complex roots are taken with multiplicity. We prove positivity
one quadratic at a time, before taking products over the scales. The center may
be a root, and the list and the exponent may both be empty or zero.
-/

namespace NeonLean

open scoped ComplexOrder

noncomputable section

/-- Real parts of all complex roots with multiplicity. For a real-rooted polynomial
this is exactly its multiset of real roots. -/
def realRootMultiset (p : Polynomial ℝ) : Multiset ℝ :=
  (p.aroots ℂ).map Complex.re

theorem evalComplex_factorization {p : Polynomial ℝ} (hp : IsRealRooted p) (z : ℂ) :
    evalComplex p z =
      (p.leadingCoeff : ℂ) * ((realRootMultiset p).map (fun a : ℝ => z - (a : ℂ))).prod := by
  have hs : (p.map (algebraMap ℝ ℂ)).Splits := IsAlgClosed.splits _
  rw [evalComplex, ← Polynomial.aeval_def, hs.aeval_eq_prod_aroots,
    realRootMultiset, Multiset.map_map]
  congr 1
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro a ha
  have hzero : evalComplex p a = 0 := (Polynomial.mem_aroots.mp ha).2
  have har : (a.re : ℂ) = a :=
    Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (hp.2 a hzero))
  simp only [Function.comp_apply, har]

/-- V5 (1.3), with no restriction on the scale or center. -/
theorem evalComplex_pair {p : Polynomial ℝ} (hp : IsRealRooted p) (x b : ℝ) (w : ℂ) :
    evalComplex p ((x : ℂ) + Complex.I * (b : ℂ) * w) *
      evalComplex p ((x : ℂ) - Complex.I * (b : ℂ) * w) =
      (p.leadingCoeff : ℂ) ^ 2 *
        ((realRootMultiset p).map (fun a : ℝ =>
          ((x : ℂ) - (a : ℂ)) ^ 2 + (b : ℂ) ^ 2 * w ^ 2)).prod := by
  rw [evalComplex_factorization hp, evalComplex_factorization hp, mul_mul_mul_comm,
    ← pow_two, ← Multiset.prod_map_mul]
  congr 1
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro a _
  rw [add_sub_right_comm, sub_right_comm, linear_factor_pair]

/-- The derivative signs of a single quadratic in (1.3). -/
theorem positiveJet_quadratic (x a b : ℝ) :
    PositiveJet (fun w => ((x : ℂ) - (a : ℂ)) ^ 2 + (b : ℂ) ^ 2 * w ^ 2) := by
  intro n
  cases n with
  | zero =>
    simp only [iteratedDeriv_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero]
    exact Complex.sq_nonneg_iff.mpr (by simp)
  | succ n =>
    rw [iteratedDeriv_const_add (Nat.succ_pos n), iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_pow_zero]
    refine mul_nonneg (Complex.sq_nonneg_iff.mpr (by simp)) ?_
    split <;> norm_num [Complex.nonneg_iff, Nat.factorial]

private theorem quadraticProduct (x b : ℝ) (s : Multiset ℝ) :
    let g : ℂ → ℂ := fun w => (s.map fun a : ℝ =>
      ((x : ℂ) - (a : ℂ)) ^ 2 + (b : ℂ) ^ 2 * w ^ 2).prod
    Differentiable ℂ g ∧ PositiveJet g := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    exact ⟨differentiable_const _, positiveJet_const zero_le_one⟩
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have d : Differentiable ℂ (fun w : ℂ =>
        ((x : ℂ) - (a : ℂ)) ^ 2 + (b : ℂ) ^ 2 * w ^ 2) := by fun_prop
    exact ⟨d.mul ih.1, (positiveJet_quadratic x a b).mul ih.2 d ih.1⟩

private theorem pairedPolynomial {p : Polynomial ℝ} (hp : IsRealRooted p) (x b : ℝ) :
    let g : ℂ → ℂ := fun w =>
      evalComplex p ((x : ℂ) + Complex.I * (b : ℂ) * w) *
      evalComplex p ((x : ℂ) - Complex.I * (b : ℂ) * w)
    Differentiable ℂ g ∧ PositiveJet g := by
  simp only [evalComplex_pair hp]
  have h := quadraticProduct x b (realRootMultiset p)
  have hc : 0 ≤ (p.leadingCoeff : ℂ) ^ 2 := Complex.sq_nonneg_iff.mpr (by simp)
  exact ⟨(differentiable_const _).mul h.1,
    (positiveJet_const hc).mul h.2 (differentiable_const _) h.1⟩

private theorem polynomialProduct (bs : List ℝ) (r : ℕ) {p : Polynomial ℝ}
    (hp : IsRealRooted p) (x : ℝ) :
    Differentiable ℂ (shiftedProduct bs r (evalComplex p) x) ∧
      PositiveJet (shiftedProduct bs r (evalComplex p) x) := by
  induction bs with
  | nil =>
    have hr : evalComplex p (x : ℂ) = (↑(p.eval x) : ℂ) := by
      change Polynomial.aeval (algebraMap ℝ ℂ x) p = algebraMap ℝ ℂ (p.eval x)
      exact Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval _ _
    unfold shiftedProduct
    simp only [hr, List.map_nil, List.prod_nil, mul_one, pow_mul]
    have hs : 0 ≤ (↑(p.eval x) : ℂ) ^ 2 := Complex.sq_nonneg_iff.mpr (by simp)
    exact ⟨differentiable_const _, positiveJet_const (pow_nonneg hs r)⟩
  | cons b bs ih =>
    rw [show shiftedProduct (b :: bs) r (evalComplex p) x = _ from
      funext (shiftedProduct_cons b bs r (evalComplex p) x)]
    have h := pairedPolynomial hp x b
    exact ⟨h.1.mul ih.1, h.2.mul ih.2 h.1 ih.1⟩

/-- Necessity for a polynomial, including the empty shift list. -/
theorem testNonneg_evalComplex (bs : List ℝ) (r : ℕ) {p : Polynomial ℝ}
    (hp : IsRealRooted p) : TestNonneg bs r (evalComplex p) :=
  (testNonneg_iff_jet bs r _).mpr fun x => (polynomialProduct bs r hp x).2

end
end NeonLean
