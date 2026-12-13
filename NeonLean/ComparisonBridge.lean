module

public import NeonLean.GrowthComparison
public import NeonLean.FiniteOrderBridge

@[expose] public section

/-! The original polynomial test implies both inequalities in (4.1).
The import of FiniteOrderBridge supplies normalizedPair and TestNonneg.even_pair.
Only that normalization is used, with no appeal to the recurrence. -/
namespace NeonLean
open Recurrence

/-- Normalize the fixed list once, before choosing the zero multiplicity,
leading coefficient, input, translation center or radius. -/
theorem manuscript_growth_comparison (s : GroupedScales) :
    ∃ d : ℝ, 0 < d ∧ 1 ∈ s.expand.map (· * d) ∧
      (∀ b ∈ s.expand.map (· * d), b ≤ 1) ∧
      ∀ (r : ℕ) (c : ℝ), 0 < c → ∀ f : ℂ → ℂ, IsRealEntire f →
      PolynomialTestNonneg (s.polynomial r c) f →
      (f ≠ 0 → ∃ a : ℝ, f a ≠ 0) ∧
      ∀ a : ℝ, f a ≠ 0 →
        let ψ := normalizedPair f a
        let Φ := axisGrowth (s.expand.map (· * d)) ψ
        ∀ R : ℝ, 0 < R →
          maxLog ψ R ≤ growthFactor s.expand.length * Φ (2*R) ∧
          Φ R ≤ 2 * (s.expand.length : ℝ) * maxLog ψ R ∧
          (ψ ≠ 1 → 0 < Φ R) := by
  obtain ⟨d, hd, hm, hle⟩ := s.admissible.normalize_scales
  refine ⟨d, hd, hm, hle, ?_⟩
  intro r c hc f hf ht
  rw [s.polynomial_eq, polynomialTestNonneg_iff _ _ hc] at ht
  refine ⟨fun hn => (eventually_real_nonzero hf.1 hn 0).exists, ?_⟩
  intro a ha
  have h := ht.even_pair s.admissible hf hd hm hle ha
  dsimp only
  intro R hR
  obtain ⟨hl, hu⟩ := h.growth_comparison R hR
  rw [List.length_map] at hl hu
  exact ⟨hl, hu, fun hne => h.axis_pos hne hR⟩

end NeonLean
