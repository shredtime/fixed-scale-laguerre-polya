module

public import NeonLean.Scales
public import NeonLean.Approximation
public import NeonLean.PolynomialBridge

@[expose] public section

/-! Comparison of two propositions. Neither implication of the proposed
characterization is assumed or asserted by this equivalence. -/
namespace NeonLean
open Polynomial Filter
noncomputable section

/-- The literal grouped polynomial of V5 (1.2). -/
def GroupedScales.polynomial (s : GroupedScales) (r : ℕ) (c : ℝ) : Polynomial ℝ :=
  C c * X ^ (2 * r) *
    (s.scales.map (fun b => (X ^ 2 + C (b ^ 2)) ^ s.mult b)).prod

theorem GroupedScales.polynomial_eq (s : GroupedScales) (r : ℕ) (c : ℝ) :
    s.polynomial r c = testPolynomial s.expand r c := by
  unfold GroupedScales.polynomial testPolynomial
  rw [s.prod_expand]

/-- A statement using ordered distinct scales, genuine polynomial roots with
multiplicity, a positive leading coefficient and one locally uniform sequence. -/
def ManuscriptStatement : Prop :=
  ∀ (s : GroupedScales) (r : ℕ) (c : ℝ), 0 < c → ∀ f : ℂ → ℂ, IsRealEntire f →
    ((∃ p : ℕ → Polynomial ℝ, (∀ n, IsRealRooted (p n)) ∧
      TendstoLocallyUniformly (fun n => evalComplex (p n)) f atTop) ↔
      PolynomialTestNonneg (s.polynomial r c) f)

theorem fixedScaleStatement_iff_manuscript : FixedScaleStatement ↔ ManuscriptStatement := by
  rw [fixedScaleStatement_iff_grouped]
  constructor
  · intro h s r c hc f hf
    rw [← inLP_iff_locallyUniformly, s.polynomial_eq, polynomialTestNonneg_iff _ _ hc,
      ← s.test_iff]
    exact h s r f hf
  · intro h s r f hf
    have e := h s r 1 one_pos f hf
    rw [← inLP_iff_locallyUniformly, s.polynomial_eq, polynomialTestNonneg_iff _ _ one_pos,
      ← s.test_iff] at e
    exact e

end
end NeonLean
