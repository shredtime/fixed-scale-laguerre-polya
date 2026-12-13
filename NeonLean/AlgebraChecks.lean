module

public import Mathlib

@[expose] public section

/-! Algebraic identities in V5 §§1, 6 and 8. -/

namespace NeonLean

/-- Elementary conjugate-shift factor used in V5 equation (1.3).
The variable w is complex, so the identity is suitable for Taylor series. -/
theorem linear_factor_pair (x a b : ℝ) (w : ℂ) :
    ((x : ℂ) - (a : ℂ) + Complex.I * (b : ℂ) * w) *
    ((x : ℂ) - (a : ℂ) - Complex.I * (b : ℂ) * w) =
    ((x : ℂ) - (a : ℂ)) ^ 2 + (b : ℂ) ^ 2 * w ^ 2 := by
  calc
    _ = ((x : ℂ) - (a : ℂ)) ^ 2 -
        Complex.I ^ 2 * (b : ℂ) ^ 2 * w ^ 2 := by ring
    _ = _ := by rw [Complex.I_sq]; ring

/-- Real polynomial calculation for the order-four rigidity endpoint.
The complex real-part bridge appears in NeonLean.Rigidity. -/
theorem quartic_endpoint_identity (x b : ℝ) :
    (x - b) ^ 4 + (x + b) ^ 4 -
      2 * (x ^ 4 - 6 * x ^ 2 * b ^ 2 + b ^ 4) =
      24 * x ^ 2 * b ^ 2 := by
  ring

/-- Cubic contribution to the vertical shift in the lifting step. -/
theorem cubic_vertical_real_part (x b y : ℝ) :
    (((x : ℂ) + Complex.I * (b : ℂ) * (y : ℂ)) ^ 3 +
     ((x : ℂ) - Complex.I * (b : ℂ) * (y : ℂ)) ^ 3).re =
    2 * x ^ 3 - 6 * x * b ^ 2 * y ^ 2 := by
  simp [pow_succ, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im]
  ring

#print axioms linear_factor_pair
#print axioms quartic_endpoint_identity
#print axioms cubic_vertical_real_part

end NeonLean
