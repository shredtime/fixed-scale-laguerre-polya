module

public import NeonLean.L4.Limit
public import NeonLean.L4.Extract
public import NeonLean.L4.Symmetry

@[expose] public section

/-! Sufficiency for the exact unrestricted statements in the preserved L0
modules. All normalizations, zero information and growth bounds are derived. -/
namespace NeonLean
open Filter L4 Recurrence
open scoped Topology
noncomputable section

variable {bs : List ℝ} {r : ℕ} {f : ℂ → ℂ}

/-- One fixed scale normalization works for all real centers of the same input. -/
theorem TestNonneg.all_pairs (ht : TestNonneg bs r f) (hb : Admissible bs)
    (hf : IsRealEntire f) :
    ∃ cs : List ℝ, ∀ x : ℝ, f x ≠ 0 → EvenTest cs (normalizedPair f x) := by
  obtain ⟨d, hd, hm, hle⟩ := hb.normalize_scales
  exact ⟨_, fun _ hx => ht.even_pair hb hf hd hm hle hx⟩

/-- The signed-zero series, common nonnegative Gaussian parameter and
two approximation statements for a normalized input. The multiplicities
are the actual local orders by Cutoff.mult_eq_analyticOrder. -/
theorem TestNonneg.gaussian_exhaustion (ht : TestNonneg bs r f) (hb : Admissible bs)
    (hf : IsRealEntire f) (h0 : f 0 = 1) :
    ∃ (a : Cutoff f) (γ : ℝ), 0 ≤ γ ∧
      (∀ x : ℝ, f x ≠ 0 →
        Summable (fun t : ℝ => (a.m t : ℝ) / (t - x)^2) ∧
        (deriv (logDeriv f) (x : ℂ)).re + (∑' t : ℝ, (a.m t : ℝ) / (t-x)^2) = -2 * γ ∧
        (∀ n, |x| < rad n → a.D n x ≤ 0) ∧
        Tendsto (fun n => a.D n x) atTop (𝓝 (-2 * γ)) ∧
        TendstoLocallyUniformlyOn
          (fun n z => (∏ t ∈ a.F n, (1 - z ^ 2 / ((t : ℂ) - x) ^ 2) ^ (a.m t)) *
            Complex.exp (↑(a.D n x) * z ^ 2)) (normalizedPair f x) atTop Set.univ) ∧
      TendstoLocallyUniformlyOn a.approximant f L3.tail Set.univ := by
  have hn : f ≠ 0 := by intro he; simp [he] at h0
  let a := cutoff hf h0 (fun _ hz => ht.real_zeros hb hf hn hz)
  obtain ⟨cs, hp⟩ := ht.all_pairs hb hf
  have hz : f ↑(0 : ℝ) ≠ 0 := by simp [h0]
  have hs := (a.gaussian hf h0 0 hz (hp 0 hz)).2.1
  refine ⟨a, -a.coeff 0 / 2, by linarith, ?_, a.convergence hf h0 hp⟩
  intro x hx
  have he : a.coeff x = -2 * (-a.coeff 0 / 2) := by rw [a.coeff_eq hf h0 hp x hx]; ring
  obtain ⟨hsm, _, hlim⟩ := a.gaussian hf h0 x hx (hp x hx)
  rw [he] at hlim
  exact ⟨hsm, he, a.sign hf h0 x hx (hp x hx), hlim,
    (a.paired_approximation hf h0 x hx (hp x hx)).2⟩

/-- Sufficiency even without a distinct-scales premise, after normalizing f. -/
theorem TestNonneg.normalized_inLP (ht : TestNonneg bs r f) (hb : Admissible bs)
    (hf : IsRealEntire f) (h0 : f 0 = 1) : InLP f := by
  have hn : f ≠ 0 := by intro he; simp [he] at h0
  obtain ⟨cs, hp⟩ := ht.all_pairs hb hf
  exact (cutoff hf h0 (fun _ hz => ht.real_zeros hb hf hn hz)).lift_to_lp hf h0 hp

/-- The exact remaining normalized proposition of L0. -/
theorem normalized_mixed_forward : NormalizedMixedForward := by
  intro B g hb _ _ _ hf h0 _ ht
  exact ht.normalized_inLP hb hf h0

/-- The unrestricted forward implication for all mixed lists. -/
theorem mixed_scale_forward : MixedScaleForward :=
  mixedScaleForward_iff_normalized.mpr normalized_mixed_forward

/-- All admissible lists, all zero-root multiplicities and all real entire inputs. -/
theorem fixed_scale_characterization : FixedScaleStatement :=
  fixedScaleStatement_iff_mixed.mpr mixed_scale_forward

/-- The literal grouped-polynomial and sequence statement of frozen V5. -/
theorem manuscript_characterization : ManuscriptStatement :=
  fixedScaleStatement_iff_manuscript.mp fixed_scale_characterization

/-- Expanded type for independent comparison of the quantifiers and both sides. -/
theorem characterization (s : GroupedScales) (r : ℕ) (c : ℝ) (hc : 0 < c)
    (f : ℂ → ℂ) (hf : IsRealEntire f) :
    (∃ p : ℕ → Polynomial ℝ, (∀ n, IsRealRooted (p n)) ∧
      TendstoLocallyUniformly (fun n => evalComplex (p n)) f atTop) ↔
    PolynomialTestNonneg (s.polynomial r c) f :=
  manuscript_characterization s r c hc f hf

end
end NeonLean
