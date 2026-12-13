module
public import NeonLean.Statement

@[expose] public section

/-!
## From the polynomial in V5 (1.2) to the product in (1.1)

Repeated entries of the list are repeated quadratic factors. All equalities below
use multisets of roots. No cancellation of a value of the input function occurs.
-/

namespace NeonLean
noncomputable section
open Polynomial

/-- The expanded real test polynomial. -/
def testPolynomial (bs : List ℝ) (r : ℕ) (c : ℝ) : Polynomial ℝ :=
  C c * X ^ (2 * r) * (bs.map (fun b : ℝ => X ^ 2 + C (b ^ 2))).prod

/-- Each occurrence of a scale contributes both shifts, including repetitions. -/
def pairedRoots : List ℝ → Multiset ℂ
  | [] => 0
  | b :: bs => {Complex.I * (b : ℂ)} + {-(Complex.I * (b : ℂ))} + pairedRoots bs

theorem pairedRoots_card (bs : List ℝ) : (pairedRoots bs).card = 2 * bs.length := by
  induction bs with
  | nil => simp [pairedRoots]
  | cons b bs ih =>
    simp [pairedRoots, ih]
    omega

theorem testPolynomial_leadingCoeff (bs : List ℝ) (r : ℕ) (c : ℝ) :
    (testPolynomial bs r c).leadingCoeff = c := by
  have hm : (bs.map (fun b : ℝ => X ^ 2 + C (b ^ 2))).prod.Monic := by
    induction bs with
    | nil => exact monic_one
    | cons b bs ih =>
      rw [List.map_cons, List.prod_cons]
      exact (monic_X_pow_add_C _ (by decide : 2 ≠ 0)).mul ih
  rw [testPolynomial, leadingCoeff_mul_monic hm, leadingCoeff_C_mul_X_pow]

/-- Evenness as an identity of real polynomials, before any evaluation. -/
theorem testPolynomial_comp_neg_X (bs : List ℝ) (r : ℕ) (c : ℝ) :
    (testPolynomial bs r c).comp (-X) = testPolynomial bs r c := by
  have hp : ((bs.map (fun b : ℝ => X ^ 2 + C (b ^ 2))).prod).comp (-X) =
      (bs.map (fun b : ℝ => X ^ 2 + C (b ^ 2))).prod := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons, List.prod_cons, mul_comp, add_comp, pow_comp, X_comp,
        neg_sq, C_comp, ih]
  rw [testPolynomial, mul_comp, hp, mul_comp, C_comp, pow_comp, X_comp, pow_mul, neg_sq,
    ← pow_mul]

theorem testQuadratic_factorization (b : ℝ) :
    (X ^ 2 + C (b ^ 2)).map (algebraMap ℝ ℂ) =
      (X - C (Complex.I * (b : ℂ))) * (X - C (-(Complex.I * (b : ℂ)))) := by
  rw [Polynomial.map_add, Polynomial.map_pow, map_X, map_C, map_neg, sub_neg_eq_add,
    mul_comm, ← sq_sub_sq, ← map_pow, mul_pow, Complex.I_sq, neg_one_mul,
    map_neg, sub_neg_eq_add, ← Complex.ofReal_pow]
  rfl

theorem testPolynomial_factorization (bs : List ℝ) (r : ℕ) (c : ℝ) :
    (testPolynomial bs r c).map (algebraMap ℝ ℂ) =
      C (c : ℂ) * (((2 * r) • ({0} : Multiset ℂ) + pairedRoots bs).map
        (fun z => X - C z)).prod := by
  have hp : (bs.map (fun b : ℝ => X ^ 2 + C (b ^ 2))).prod.map (algebraMap ℝ ℂ) =
      ((pairedRoots bs).map (fun z => X - C z)).prod := by
    induction bs with
    | nil => simp [pairedRoots]
    | cons b bs ih =>
      rw [List.map_cons, List.prod_cons, Polynomial.map_mul, testQuadratic_factorization, ih]
      simp only [pairedRoots, Multiset.map_add, Multiset.map_singleton, Multiset.prod_add,
        Multiset.prod_singleton]
  rw [testPolynomial, Polynomial.map_mul, hp, Polynomial.map_mul, map_C, Polynomial.map_pow,
    map_X, Multiset.map_add, Multiset.prod_add, Multiset.map_nsmul, Multiset.prod_nsmul,
    Multiset.map_singleton, Multiset.prod_singleton, map_zero, sub_zero, mul_assoc]
  rfl

theorem testPolynomial_natDegree (bs : List ℝ) (r : ℕ) {c : ℝ} (hc : 0 < c) :
    (testPolynomial bs r c).natDegree = 2 * (r + bs.length) := by
  have h : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  rw [← natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
    testPolynomial_factorization, natDegree_C_mul h, natDegree_multiset_prod_X_sub_C_eq_card,
    Multiset.card_add, Multiset.card_nsmul, Multiset.card_singleton, pairedRoots_card,
    mul_one, mul_add]

theorem testPolynomial_natDegree_ge_two {bs : List ℝ} (hb : Admissible bs) (r : ℕ)
    {c : ℝ} (hc : 0 < c) : 2 ≤ (testPolynomial bs r c).natDegree := by
  rw [testPolynomial_natDegree bs r hc]
  have hl : 0 < bs.length := List.length_pos_iff.mpr hb.1
  omega

/-- Exact multiplicities over ℂ, also for zero exponent and repeated scales. -/
theorem testPolynomial_aroots (bs : List ℝ) (r : ℕ) {c : ℝ} (hc : 0 < c) :
    (testPolynomial bs r c).aroots ℂ = (2 * r) • ({0} : Multiset ℂ) + pairedRoots bs := by
  rw [aroots_def, testPolynomial_factorization,
    roots_C_mul _ (Complex.ofReal_ne_zero.mpr hc.ne'), roots_multiset_prod_X_sub_C]

theorem pairedRoots_count (bs : List ℝ) (a : ℝ) :
    (pairedRoots bs).count (Complex.I * (a : ℂ)) = bs.count a + bs.count (-a) := by
  induction bs with
  | nil => simp [pairedRoots]
  | cons b bs ih =>
    have h₁ : Complex.I * (a : ℂ) = Complex.I * (b : ℂ) ↔ b = a := by
      rw [mul_right_inj' Complex.I_ne_zero, Complex.ofReal_inj, eq_comm]
    have h₂ : Complex.I * (a : ℂ) = -(Complex.I * (b : ℂ)) ↔ b = -a := by
      rw [← mul_neg, ← Complex.ofReal_neg, mul_right_inj' Complex.I_ne_zero,
        Complex.ofReal_inj]
      constructor <;> intro he <;> linarith
    simp only [pairedRoots, Multiset.count_add, Multiset.count_singleton, h₁, h₂, ih,
      List.count_cons, beq_iff_eq]
    omega

/-- For positive scales the quadratic factors contribute no roots at zero. -/
theorem testPolynomial_zero_count {bs : List ℝ} (hb : Admissible bs) (r : ℕ)
    {c : ℝ} (hc : 0 < c) : ((testPolynomial bs r c).aroots ℂ).count 0 = 2 * r := by
  have h : (0 : ℝ) ∉ bs := fun h => (lt_irrefl _ (hb.2 0 h))
  have h₀ : (pairedRoots bs).count 0 = 0 := by
    simpa [List.count_eq_zero_of_not_mem h] using pairedRoots_count bs 0
  rw [testPolynomial_aroots bs r hc, Multiset.count_add, Multiset.count_nsmul,
    Multiset.count_singleton_self, h₀, mul_one, add_zero]

/-- Every positive magnitude occurs at each sign exactly as often as in the list. -/
theorem testPolynomial_scale_count {bs : List ℝ} (hb : Admissible bs) (r : ℕ)
    {c : ℝ} (hc : 0 < c) {a : ℝ} (ha : 0 < a) :
    ((testPolynomial bs r c).aroots ℂ).count (Complex.I * (a : ℂ)) = bs.count a ∧
    ((testPolynomial bs r c).aroots ℂ).count (-(Complex.I * (a : ℂ))) = bs.count a := by
  have hn : -a ∉ bs := fun h => (not_lt_of_ge (neg_nonpos.mpr ha.le)) (hb.2 _ h)
  have h : Complex.I * (a : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr ha.ne')
  have h' : (pairedRoots bs).count (-(Complex.I * (a : ℂ))) = bs.count a := by
    simpa [List.count_eq_zero_of_not_mem hn] using pairedRoots_count bs (-a)
  simp only [testPolynomial_aroots bs r hc, Multiset.count_add, Multiset.count_nsmul,
    Multiset.count_singleton, ite_eq_right h, ite_eq_right (neg_ne_zero.mpr h), mul_zero, zero_add,
    h', pairedRoots_count, List.count_eq_zero_of_not_mem hn, add_zero, and_self]

/-- V5 (1.1) in terms of the complex roots of a real polynomial. -/
def rootProduct (p : Polynomial ℝ) (f : ℂ → ℂ) (x : ℝ) (w : ℂ) : ℂ :=
  ((p.aroots ℂ).map (fun z => f ((x : ℂ) + z * w))).prod

theorem rootProduct_eq_shiftedProduct (bs : List ℝ) (r : ℕ) {c : ℝ} (hc : 0 < c)
    (f : ℂ → ℂ) (x : ℝ) :
    rootProduct (testPolynomial bs r c) f x = shiftedProduct bs r f x := by
  funext w
  rw [rootProduct, testPolynomial_aroots bs r hc, Multiset.map_add, Multiset.prod_add,
    Multiset.map_nsmul, Multiset.prod_nsmul, Multiset.map_singleton, Multiset.prod_singleton,
    zero_mul, add_zero, shiftedProduct]
  apply congrArg (fun z : ℂ => f (x : ℂ) ^ (2 * r) * z)
  induction bs with
  | nil => simp [pairedRoots]
  | cons b bs ih =>
    simp only [pairedRoots, Multiset.map_add, Multiset.prod_add, Multiset.map_singleton,
      Multiset.prod_singleton, List.map_cons, List.prod_cons, neg_mul, ← sub_eq_add_neg, ih]

def rootCoeff (p : Polynomial ℝ) (f : ℂ → ℂ) (x : ℝ) (n : ℕ) : ℂ :=
  iteratedDeriv (2 * n) (rootProduct p f x) (0 : ℂ) / (Nat.factorial (2 * n) : ℂ)

theorem rootCoeff_eq_cardonCoeff (bs : List ℝ) (r : ℕ) {c : ℝ} (hc : 0 < c)
    (f : ℂ → ℂ) (x : ℝ) (n : ℕ) :
    rootCoeff (testPolynomial bs r c) f x n = cardonCoeff bs r f x n := by
  rw [rootCoeff, rootProduct_eq_shiftedProduct bs r hc, cardonCoeff]

/-- The coefficient must be a nonnegative real number in ℂ. -/
def PolynomialTestNonneg (p : Polynomial ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ (x : ℝ) (n : ℕ), ∃ a : ℝ, 0 ≤ a ∧ rootCoeff p f x n = (a : ℂ)

theorem polynomialTestNonneg_iff (bs : List ℝ) (r : ℕ) {c : ℝ} (hc : 0 < c) (f : ℂ → ℂ) :
    PolynomialTestNonneg (testPolynomial bs r c) f ↔ TestNonneg bs r f := by
  unfold PolynomialTestNonneg TestNonneg
  simp only [rootCoeff_eq_cardonCoeff bs r hc]
  constructor
  · intro h x n
    obtain ⟨a, ha, he⟩ := h x n
    rw [he]
    exact ⟨ha, rfl⟩
  · intro h x n
    exact ⟨_, (h x n).1, Complex.ext rfl (h x n).2⟩

end
end NeonLean
