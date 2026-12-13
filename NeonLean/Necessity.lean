module

public import NeonLean.PolynomialCase
public import NeonLean.LimitTransfer

@[expose] public section

namespace NeonLean

/-- V5 §1, necessity. Even pure zero-shift tests have this direction. -/
theorem InLP.testNonneg {f : ℂ → ℂ} (hf : InLP f) (bs : List ℝ) (r : ℕ) :
    TestNonneg bs r f :=
  hf.testNonneg_of_polynomial (fun _ hp => testNonneg_evalComplex bs r hp)

end NeonLean
