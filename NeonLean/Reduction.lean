module

public import NeonLean.Correspondence
public import NeonLean.ScaleReduction
public import NeonLean.Normalization
public import NeonLean.RealZeros

@[expose] public section

/-! The remaining task as a proposition. All extra conditions below are consequences
of the input tests after a reversible normalization, as checked by the equivalence. -/
namespace NeonLean

def NormalizedMixedForward : Prop :=
  ∀ (bs : List ℝ) (f : ℂ → ℂ),
    Admissible bs → HasTwoScales bs → 1 ∈ bs → (∀ b ∈ bs, b ≤ 1) →
    IsRealEntire f → f 0 = 1 → (∀ z, f z = 0 → z.im = 0) →
    TestNonneg bs 0 f → InLP f

theorem mixedScaleForward_iff_normalized : MixedScaleForward ↔ NormalizedMixedForward := by
  constructor
  · intro h bs f hb ht _ _ hf _ _ htest
    exact h bs 0 f hb ht hf htest
  · intro h bs r f hb ht hf htest
    by_cases hn : f = 0
    · subst f; exact inLP_zero
    obtain ⟨c, hc, hm, hle⟩ := hb.normalize_scales
    have hcTest := (htest.remove_zeroFactor hf).scale hf.1 hc.le
    obtain ⟨g, hg, h0, hgTest, hLP⟩ := exists_normalization hf hn hcTest
    have hne : g ≠ 0 := by
      intro e
      simp [e] at h0
    have hr : ∀ z, g z = 0 → z.im = 0 :=
      fun _ hz => hgTest.real_zeros (hb.scale hc) hg hne hz
    exact hLP.mp (h _ g (hb.scale hc) (ht.scale hc) hm hle hg h0 hr hgTest)

/-- A verified reduction of the full theorem, with no proof of the right side yet. -/
theorem manuscript_iff_normalized : ManuscriptStatement ↔ NormalizedMixedForward :=
  fixedScaleStatement_iff_manuscript.symm.trans
    (fixedScaleStatement_iff_mixed.trans mixedScaleForward_iff_normalized)

/-- Full necessity for the literal polynomial and the sequence definition in §1. -/
theorem manuscript_necessity (s : GroupedScales) (r : ℕ) {c : ℝ} (hc : 0 < c)
    {f : ℂ → ℂ} (hf : ∃ p : ℕ → Polynomial ℝ, (∀ n, IsRealRooted (p n)) ∧
      TendstoLocallyUniformly (fun n => evalComplex (p n)) f Filter.atTop) :
    PolynomialTestNonneg (s.polynomial r c) f := by
  rw [s.polynomial_eq, polynomialTestNonneg_iff _ _ hc]
  exact (inLP_iff_locallyUniformly.mpr hf).testNonneg _ _

end NeonLean
