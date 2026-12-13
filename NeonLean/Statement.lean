module

public import Mathlib

@[expose] public section

/-!
# V5 target propositions

This file encodes the manuscript's proposition, not a proof of it.
A nonempty list of positive scales represents the multiset of nonzero
imaginary root pairs, with each scale repeated according to multiplicity.
The parameter r is half the multiplicity of the zero root.
The list is fixed before the universal quantifiers over centers and orders.

These definitions make no claim that the propositions are true.
-/

namespace NeonLean

noncomputable section

/-- Real on the real axis and holomorphic on the whole complex plane. -/
def IsRealEntire (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∀ x : ℝ, (f (x : ℂ)).im = 0

/-- Evaluate a real polynomial on the complex plane. -/
def evalComplex (p : Polynomial ℝ) (z : ℂ) : ℂ :=
  p.eval₂ (algebraMap ℝ ℂ) z

/-- Nonzero real polynomial whose complex zeros are all real. -/
def IsRealRooted (p : Polynomial ℝ) : Prop :=
  p ≠ 0 ∧ ∀ z : ℂ, evalComplex p z = 0 → z.im = 0

/-- Disk-uniform polynomial approximation definition of LP.
Zero belongs to the class by approximation by nonzero constants. -/
def InLP (f : ℂ → ℂ) : Prop :=
  ∀ (R ε : ℝ), 0 < R → 0 < ε →
    ∃ p : Polynomial ℝ, IsRealRooted p ∧
      ∀ z : ℂ, ‖z‖ ≤ R → ‖evalComplex p z - f z‖ < ε

/-- There must be a nonzero imaginary root pair. Repeated scales are allowed. -/
def Admissible (bs : List ℝ) : Prop :=
  bs ≠ [] ∧ ∀ b ∈ bs, 0 < b

/-- The potentially new regime of V5. -/
def HasTwoScales (bs : List ℝ) : Prop :=
  ∃ (b c : ℝ), b ∈ bs ∧ c ∈ bs ∧ b ≠ c

/-- Cardon's generating function. The leading coefficient of the test
polynomial is irrelevant because the product depends only on its roots. -/
def shiftedProduct (bs : List ℝ) (r : ℕ) (f : ℂ → ℂ)
    (x : ℝ) (w : ℂ) : ℂ :=
  f (x : ℂ) ^ (2 * r) *
    (bs.map (fun b : ℝ =>
      f ((x : ℂ) + Complex.I * (b : ℂ) * w) *
      f ((x : ℂ) - Complex.I * (b : ℂ) * w))).prod

/-- Coefficient of w^(2*n), using the complex Taylor derivative. -/
def cardonCoeff (bs : List ℝ) (r : ℕ) (f : ℂ → ℂ)
    (x : ℝ) (n : ℕ) : ℂ :=
  iteratedDeriv (2 * n) (shiftedProduct bs r f x) (0 : ℂ) /
    (Nat.factorial (2 * n) : ℂ)

/-- The coefficient must be real AND nonnegative, not just have a
nonnegative real part. The same fixed list is tested at every x and n. -/
def TestNonneg (bs : List ℝ) (r : ℕ) (f : ℂ → ℂ) : Prop :=
  ∀ (x : ℝ) (n : ℕ),
    0 ≤ (cardonCoeff bs r f x n).re ∧
    (cardonCoeff bs r f x n).im = 0

/-- Full V5 target, including the established single-scale case.
This is a proposition definition, deliberately not an asserted theorem. -/
def FixedScaleStatement : Prop :=
  ∀ (bs : List ℝ) (r : ℕ) (f : ℂ → ℂ),
    Admissible bs → IsRealEntire f →
      (InLP f ↔ TestNonneg bs r f)

/-- The potentially original direction, separated from the classical cases. -/
def MixedScaleForward : Prop :=
  ∀ (bs : List ℝ) (r : ℕ) (f : ℂ → ℂ),
    Admissible bs → HasTwoScales bs → IsRealEntire f →
      TestNonneg bs r f → InLP f

#check FixedScaleStatement
#check MixedScaleForward
#print FixedScaleStatement

end
end NeonLean
