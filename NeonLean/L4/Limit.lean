module

public import NeonLean.L4.Sign
public import NeonLean.L4.Normal
public import NeonLean.L4.Approx
public import NeonLean.L4.Recover

@[expose] public section

/-! A locally bounded family approximates the original function. The linear
coefficient may be unbounded and is always combined with the finite product. -/
namespace NeonLean.L4.Cutoff
open Filter Recurrence
open scoped Topology
noncomputable section

variable {bs : List ℝ} {f : ℂ → ℂ} (a : Cutoff f)

def slopeCoeff (n : ℕ) : ℝ := (deriv f 0).re + ∑ t ∈ a.F n, (a.m t : ℝ) / t

def approximant (n : ℕ) (z : ℂ) : ℂ :=
  Q (a.F n) a.m z * Complex.exp (↑(a.slopeCoeff n) * z + ↑(a.D n 0 / 2) * z ^ 2)

theorem approximant_entire (n : ℕ) : Differentiable ℂ (a.approximant n) := by
  unfold approximant Q
  fun_prop

theorem approximant_identity (hf : IsRealEntire f) (h0 : f 0 = 1) (n : ℕ) (z : ℂ) :
    a.approximant n z = Q (a.F n) a.m z *
      Complex.exp (deriv (a.g n) 0 * z + deriv (deriv (a.g n)) 0 / 2 * z ^ 2) := by
  have he : (a.D n 0 : ℂ) = deriv (deriv (a.g n)) (↑(0 : ℝ)) :=
    Complex.ext rfl (a.real_second hf n 0 (by simp [h0]) (by simpa using rad_pos n)).symm
  rw [Complex.ofReal_zero] at he
  rw [approximant, Complex.ofReal_div, Complex.ofReal_ofNat, he, slopeCoeff, a.slope hf h0]

/-- Both the inverse-square sums and the Gaussian coefficients are controlled
by the initial logarithmic curvature. This includes an empty zero set. -/
theorem origin_bounds (hf : IsRealEntire f) (h0 : f 0 = 1)
    (hp : ∀ x : ℝ, f x ≠ 0 → EvenTest bs (normalizedPair f x)) :
    ∃ c : ℝ, (∀ n, a.invSum n 0 ≤ c) ∧ ∀ n, -c ≤ a.D n 0 ∧ a.D n 0 ≤ 0 := by
  have hz : f ↑(0 : ℝ) ≠ 0 := by simp [h0]
  have hr (n) : |(0 : ℝ)| < rad n := by simpa using rad_pos n
  have hs (n) := a.sign hf h0 0 hz (hp 0 hz) n (hr n)
  refine ⟨-(deriv (logDeriv f) (↑(0 : ℝ))).re, ?_, ?_⟩
  · intro n
    linarith only [a.curvature hf n 0 hz (hr n), hs n]
  intro n
  refine ⟨?_, hs n⟩
  rw [neg_neg, a.curvature hf n 0 hz (hr n)]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => by positivity))

theorem convergence (hf : IsRealEntire f) (h0 : f 0 = 1)
    (hp : ∀ x : ℝ, f x ≠ 0 → EvenTest bs (normalizedPair f x)) :
    TendstoLocallyUniformlyOn a.approximant f L3.tail Set.univ := by
  obtain ⟨c, hc, hd⟩ := a.origin_bounds hf h0 hp
  exact a.recover hf h0 ⟨a.coeff 0, a.curvature_limit hf h0 hp⟩ a.approximant_entire
    (a.approx_bound h0 (deriv f 0).re c hc hd) (a.approximant_identity hf h0)

include a in
theorem lift_to_lp (hf : IsRealEntire f) (h0 : f 0 = 1)
    (hp : ∀ x : ℝ, f x ≠ 0 → EvenTest bs (normalizedPair f x)) : InLP f := by
  refine lp_of_limit ?_ (a.convergence hf h0 hp)
  intro n
  have hd := a.sign_all hf h0 hp n 0 (by simpa using rad_pos n)
  exact approx_inLP (a.F n) a.m (fun _ ht => a.ne_zero h0 ht) (a.slopeCoeff n)
    (a.D n 0 / 2) (by linarith only [hd])

end
end NeonLean.L4.Cutoff
