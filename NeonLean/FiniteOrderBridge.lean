module

public import NeonLean.Recurrence
public import NeonLean.Reduction
public import NeonLean.Symmetrization

@[expose] public section

/-! Transport the new recurrence from the even test back to the literal input.
Only the symmetrization is asserted to have finite order. -/
namespace NeonLean
open Filter Recurrence
noncomputable section

def normalizedPair (f : ℂ → ℂ) (a : ℝ) (z : ℂ) : ℂ :=
  f (z + a) / f a * (f (-z + a) / f a)

/-- No sign condition on f(a). The zero factor and the scale normalization
are handled before applying the even test. -/
theorem TestNonneg.even_pair {bs : List ℝ} {r : ℕ} {f : ℂ → ℂ}
    (ht : TestNonneg bs r f) (hb : Admissible bs) (hf : IsRealEntire f)
    {c : ℝ} (hc : 0 < c) (hm : 1 ∈ bs.map (· * c)) (hle : ∀ b ∈ bs.map (· * c), b ≤ 1)
    {a : ℝ} (ha : f a ≠ 0) :
    EvenTest (bs.map (· * c)) (normalizedPair f a) := by
  have htest := (ht.remove_zeroFactor hf).scale hf.1 hc.le
  obtain ⟨hg, hg0, hgtest, _⟩ := normalize_at hf htest ha
  obtain ⟨hψ, he, h0, htψ, _⟩ := hgtest.symmetrize (hb.scale hc) hg hg0
  exact ⟨hb.scale hc, hm, hle, hψ, h0, he, htψ⟩

/-- Uniform constants for each fixed list, independent of the input function,
the center, and the order of the zero-root factor. -/
theorem Admissible.symmetrized_recurrence {bs : List ℝ} (hb : Admissible bs) :
    ∃ K κ : ℝ, 1 < K ∧ 0 < κ ∧ κ < 1 ∧
    ∀ {r : ℕ} {f : ℂ → ℂ}, IsRealEntire f → TestNonneg bs r f →
    ∀ {a : ℝ}, f a ≠ 0 → RadiusRecurrence (maxLog (normalizedPair f a)) K κ := by
  obtain ⟨c, hc, hm, hle⟩ := hb.normalize_scales
  obtain ⟨K, κ, hK, hκ, hlt, hstep⟩ := uniform_step (hb.scale hc) hle
  refine ⟨K, κ, hK, hκ, hlt, ?_⟩
  intro r f hf ht a ha
  have hp := ht.even_pair hb hf hc hm hle ha
  exact ⟨maxLog_mono hp.entire.1 hp.normalized, hK, hκ, hlt,
    fun s hs => hstep hp s (zero_lt_one.trans_le hs)⟩

/-- V5 §3 consequence of the grouped polynomial test, for every allowed center.
Nonzero inputs have such centers. The zero input was handled separately in §2.
The constant pair still satisfies the recurrence and polynomial bound. -/
theorem manuscript_finite_order (s : GroupedScales) :
    ∃ K κ : ℝ, 1 < K ∧ 0 < κ ∧ κ < 1 ∧
    ∀ (r : ℕ) (c : ℝ), 0 < c → ∀ f : ℂ → ℂ, IsRealEntire f →
    PolynomialTestNonneg (s.polynomial r c) f →
    (f ≠ 0 → ∃ a : ℝ, f a ≠ 0) ∧
    ∀ a : ℝ, f a ≠ 0 →
      let ψ := normalizedPair f a
      RadiusRecurrence (maxLog ψ) K κ ∧
      (∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ R : ℝ, 1 ≤ R → maxLog ψ R ≤ C * R ^ N) ∧
      (ψ ≠ 1 →
        let ρ := limsup (fun R : ℝ => ((Real.log (maxLog ψ R) / Real.log R : ℝ) : EReal)) atTop
        0 ≤ ρ ∧ ρ ≤ ((Real.log K / Real.log κ⁻¹ : ℝ) : EReal) ∧ ρ < ⊤) := by
  obtain ⟨K, κ, hK, hκ, hlt, hrec⟩ := s.admissible.symmetrized_recurrence
  refine ⟨K, κ, hK, hκ, hlt, ?_⟩
  intro r c hc f hf ht
  rw [s.polynomial_eq, polynomialTestNonneg_iff _ _ hc] at ht
  refine ⟨fun hn => (eventually_real_nonzero hf.1 hn 0).exists, ?_⟩
  intro a ha
  have hr := hrec hf ht ha
  refine ⟨hr, hr.polynomial_bound, ?_⟩
  intro hne
  obtain ⟨d, hd, hm, hle⟩ := s.admissible.normalize_scales
  have hp := ht.even_pair s.admissible hf hd hm hle ha
  obtain ⟨hl, hu⟩ := hr.log_order_bounds (maxLog_pos hp.entire.1 hp.normalized hne zero_lt_one)
  exact ⟨hl, hu, hu.trans_lt (EReal.coe_lt_top _)⟩

end
end NeonLean
