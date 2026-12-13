module

public import NeonLean.L4.Prefix
public import NeonLean.L4.PairLimit
public import NeonLean.L4.Sums
public import NeonLean.L4.Reflection

@[expose] public section

/-! The initial inequalities supply both the sign and the sum of all
inverse squares. Two reflections force the limiting coefficient to be the
same at every eligible real center. -/
namespace NeonLean.L4.Cutoff
open Filter Metric Recurrence
open scoped Topology
noncomputable section

variable {bs : List ℝ} {f : ℂ → ℂ} (a : Cutoff f)

def coeff (x : ℝ) : ℝ := (deriv (logDeriv f) (x : ℂ)).re +
  ∑' t : ℝ, (a.m t : ℝ) / (t - x) ^ 2

theorem gaussian (hf : IsRealEntire f) (h0 : f 0 = 1) (x : ℝ) (hx : f x ≠ 0)
    (hp : EvenTest bs (normalizedPair f x)) :
    Summable (fun t : ℝ => (a.m t : ℝ) / (t - x)^2) ∧ a.coeff x ≤ 0 ∧
      Tendsto (fun n => a.D n x) atTop (𝓝 (a.coeff x)) :=
  a.squares hf x hx ((rad_top.eventually (eventually_gt_atTop |x|)).mono
    fun _ hr => a.sign hf h0 x hx hp _ hr)

/-- The finite paired products converge locally uniformly, including at
zeros. Their quadratic exponents are eventually nonpositive. -/
theorem paired_approximation (hf : IsRealEntire f) (h0 : f 0 = 1) (x : ℝ) (hx : f x ≠ 0)
    (hp : EvenTest bs (normalizedPair f x)) :
    (∀ᶠ n in atTop, a.D n x ≤ 0) ∧
    TendstoLocallyUniformlyOn
      (fun n z => (∏ t ∈ a.F n, (1 - z ^ 2 / ((t : ℂ) - x) ^ 2) ^ (a.m t)) *
        Complex.exp (↑(a.D n x) * z ^ 2)) (normalizedPair f x) atTop Set.univ :=
  ⟨(rad_top.eventually (eventually_gt_atTop |x|)).mono fun _ hr => a.sign hf h0 x hx hp _ hr,
    a.pair_limit h0 x hx (a.tails hf h0 x hx hp).1⟩

theorem coeff_eq (hf : IsRealEntire f) (h0 : f 0 = 1)
    (hp : ∀ x : ℝ, f x ≠ 0 → EvenTest bs (normalizedPair f x)) (x : ℝ) (hx : f x ≠ 0) :
    a.coeff x = a.coeff 0 := by
  have hz : f ↑(0 : ℝ) ≠ 0 := by simp [h0]
  have hn (y : ℝ) : ∀ᶠ n in atTop, a.D n y ≤ 0 :=
    (rad_top.eventually (eventually_gt_atTop |y|)).mono fun _ hr => a.sign_all hf h0 hp _ y hr
  exact two_reflections hn (a.gaussian hf h0 0 hz (hp 0 hz)).2.2
    (a.gaussian hf h0 x hx (hp x hx)).2.2 (a.tails hf h0 0 hz (hp 0 hz)).2
    (a.tails hf h0 x hx (hp x hx)).2

theorem curvature_limit (hf : IsRealEntire f) (h0 : f 0 = 1)
    (hp : ∀ x : ℝ, f x ≠ 0 → EvenTest bs (normalizedPair f x)) (x : ℝ) (hx : f x ≠ 0) :
    Tendsto (fun n => deriv (deriv (a.g n)) (x : ℂ)) atTop (𝓝 (a.coeff 0 : ℂ)) := by
  rw [← a.coeff_eq hf h0 hp x hx]
  have ht : Tendsto (fun n => (a.D n x : ℂ)) atTop (𝓝 (a.coeff x : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (a.gaussian hf h0 x hx (hp x hx)).2.2
  apply ht.congr'
  filter_upwards [rad_top.eventually (eventually_gt_atTop |x|)] with n hn
  exact Complex.ext rfl (a.real_second hf n x hx hn).symm

end
end NeonLean.L4.Cutoff
