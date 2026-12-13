module

public import NeonLean.RealZeros
public import NeonLean.Taylor

@[expose] public section

namespace NeonLean

/-- V5 §2.2. Retain the original function for the later lifting argument.
In particular, a constant symmetrization does not imply a constant input. -/
theorem TestNonneg.symmetrize {bs : List ℝ} {f : ℂ → ℂ}
    (ht : TestNonneg bs 0 f) (hb : Admissible bs) (hf : IsRealEntire f) (h0 : f 0 = 1) :
    let ψ := fun z => f z * f (-z)
    IsRealEntire ψ ∧ Function.Even ψ ∧ ψ 0 = 1 ∧ TestNonneg bs 0 ψ ∧
      ∀ z, ψ z = 0 → z.im = 0 := by
  let ψ := fun z => f z * f (-z)
  have hψ : IsRealEntire ψ := by
    refine ⟨hf.1.mul (hf.1.comp differentiable_neg), ?_⟩
    intro x
    have hn : (f (-(x : ℂ))).im = 0 := by simpa using hf.2 (-x)
    simp [ψ, Complex.mul_im, hf.2 x, hn]
  have e : Function.Even ψ := by
    intro z
    simp [ψ, mul_comm]
  have atZero : ψ 0 = 1 := by simp [ψ, h0]
  have htest : TestNonneg bs 0 ψ := ht.symmProduct hf.1
  have ne : ψ ≠ 0 := fun h => by simp [h] at atZero
  exact ⟨hψ, e, atZero, htest, fun _ hz => htest.real_zeros hb hψ ne hz⟩

end NeonLean
