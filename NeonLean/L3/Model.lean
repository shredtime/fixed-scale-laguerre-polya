module

public import NeonLean.L3.Homogenize
public import NeonLean.L3.Vertical
public import NeonLean.L3.Boundary
public import NeonLean.L3.Comparison
public import NeonLean.L3.Origin

@[expose] public section

/-! The full plane model is constructed before applying any angular exclusion.
The local submean property is proved independently at each kind of point.
See also Subharmonic.compare for the comparison principle on any closed disk. -/
namespace NeonLean
open Filter InnerProductSpace
open scoped Topology
noncomputable section

namespace L3

/-- All profile conclusions, with the scale multiplicities represented by the list. -/
structure Model (bs : List ℝ) (ρ : ℝ) (W : ℂ → ℝ) : Prop where
  positive : 0 < ρ
  continuous : Continuous W
  subharmonic : Subharmonic W
  harmonic : HarmonicOnNhd W {z : ℂ | z.im ≠ 0}
  even : Function.Even W
  reflection : ∀ z, W (star z) = W z
  origin : W 0 = 0
  axis : 0 < W Complex.I
  mass : (bs.map (fun b : ℝ => W (Complex.I * b))).sum = 1 / 2
  amplitude : W Complex.I = 1 / (2 * (bs.map (fun b => b ^ ρ)).sum)
  homogeneous : ∀ t : ℝ, 0 < t → ∀ z : ℂ, W (t * z) = t ^ ρ * W z
  circle : ∀ x : ℝ, ∀ w : ℂ, profileGap bs W x w ≤ 0
  polar : ∀ r θ : ℝ, 0 < r → 0 ≤ θ → θ ≤ Real.pi →
    W (↑r * Complex.exp (↑θ * Complex.I)) =
      W Complex.I * r ^ ρ * Real.cos (ρ * (θ - Real.pi / 2))
  trace : ∀ x : ℝ, x ≠ 0 →
    W x = W Complex.I * |x| ^ ρ * Real.cos (ρ * Real.pi / 2)

theorem profile_subharmonic {ρ A : ℝ} (hp : 0 < ρ) (hA : 0 < A)
    (hs : 0 ≤ Real.sin (ρ * Real.pi / 2)) : Subharmonic (profile ρ A) := by
  refine ⟨profile_continuous hp A, ?_⟩
  intro z
  by_cases hz : z.im = 0
  · have he : (z.re : ℂ) = z := Complex.ext rfl hz.symm
    rw [← he]
    by_cases hx : z.re = 0
    · rw [hx, Complex.ofReal_zero]
      exact profile_origin hp hA hs
    exact profile_boundary hp hA hs hx
  exact local_mean_of_harmonic (profile_harmonic ρ A z hz)

theorem model_of_tests {bs : List ℝ} {ρ A : ℝ} (hb : Admissible bs)
    (hp : 0 < ρ) (ht : Inequalities bs (fun w => w ^ (ρ : ℂ) * (A : ℂ)) 1) :
    Model bs ρ (profile ρ A) := by
  obtain ⟨hA, hm⟩ := mass_formula hb ht
  have hs := boundary_sign hb hp hA ht
  refine ⟨hp, profile_continuous hp A, profile_subharmonic hp hA hs, profile_harmonic ρ A,
    profile_even ρ A, profile_conj ρ A, ?_, ?_, ?_, ?_,
    fun _ t => profile_homogeneous ρ A t, profile_circle hb hp ht, ?_, ?_⟩
  · simp [profile, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hp.ne')]
  · rwa [profile_axis]
  · have he : bs.map (fun b : ℝ => profile ρ A (Complex.I * b)) =
        bs.map (fun b => b ^ ρ * A) := by
      refine List.map_congr_left (fun b hmem => ?_)
      rw [mul_comm, profile_homogeneous ρ A (hb.2 b hmem), profile_axis]
    rw [he, List.sum_map_mul_right]
    linarith only [hm]
  · rw [profile_axis, eq_div_iff (left_ne_zero_of_mul_eq_one hm), mul_comm]
    exact hm
  · intro r θ hr hθ hθ'
    rw [profile_axis]
    exact profile_polar ρ A hr hθ hθ'
  · intro x hx
    rw [profile_axis]
    exact profile_real ρ A hx

/-- Positive order suffices, so this includes the full requested case
strictly above two without relying on its subsequent impossibility. -/
theorem exists_model {bs : List ℝ} {f : ℂ → ℂ} (h : Recurrence.EvenTest bs f)
    (hp : 0 < Comparison.logOrder (maxLog f)) :
    ∃ (ρ : ℝ) (W : ℂ → ℝ), Comparison.logOrder (maxLog f) = (ρ : EReal) ∧ Model bs ρ W := by
  have hne : f ≠ 1 := by
    intro he
    rw [he, unit_order] at hp
    exact lt_irrefl _ hp
  obtain ⟨ρ, A, he, _, _, _, ht⟩ := homogenize h hne
  exact ⟨ρ, profile ρ A, he, model_of_tests h.admissible (EReal.coe_pos.mp (hp.trans_eq he)) ht⟩

end L3

/-- Grouped polynomial coefficient input with the original zero-root factor
and arbitrary positive leading coefficient. One normalization works for all
functions and all real translation centers where the value is nonzero. -/
theorem manuscript_homogenization (s : GroupedScales) :
    ∃ d : ℝ, 0 < d ∧ 1 ∈ s.expand.map (· * d) ∧
      (∀ b ∈ s.expand.map (· * d), b ≤ 1) ∧
      ∀ (r : ℕ) (c : ℝ), 0 < c → ∀ f : ℂ → ℂ, IsRealEntire f →
      PolynomialTestNonneg (s.polynomial r c) f →
      ∀ a : ℝ, f a ≠ 0 →
        let ψ := normalizedPair f a
        0 < Comparison.logOrder (maxLog ψ) →
        ∃ (ρ : ℝ) (W : ℂ → ℝ), Comparison.logOrder (maxLog ψ) = (ρ : EReal) ∧
          L3.Model (s.expand.map (· * d)) ρ W := by
  obtain ⟨d, hd, hm, hle⟩ := s.admissible.normalize_scales
  refine ⟨d, hd, hm, hle, ?_⟩
  intro r c hc f hf ht a ha
  rw [s.polynomial_eq, polynomialTestNonneg_iff _ _ hc] at ht
  exact L3.exists_model (ht.even_pair s.admissible hf hd hm hle ha)

end
end NeonLean
