module

public import NeonLean.L4.Base
public import NeonLean.L4.LPClosure

@[expose] public section

/-! Real-rooted polynomial approximation of finite products with a
linear and nonpositive quadratic exponential. -/
namespace NeonLean.L4
open Polynomial
noncomputable section

/-- A single quadratic handles both terms of the exponent. At a nonreal zero,
the imaginary part forces the real part times n to be n - a times the norm
squared, which is strictly positive. -/
private theorem quadratic_root {z : ℂ} {a b : ℝ} (ha : a ≤ 0) {n : ℕ}
    (hz : 1 + ((b : ℂ) * z + (a : ℂ) * z ^ 2) / (n : ℂ) = 0) : z.im = 0 := by
  by_cases hn : n = 0
  · simp [hn] at hz
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have he : (n : ℂ) + ((b : ℂ) * z + (a : ℂ) * z ^ 2) = 0 := by
    have h := congrArg (fun x : ℂ => (n : ℂ) * x) hz
    simpa only [mul_add, mul_one, mul_zero, mul_div_cancel₀ _
      (Nat.cast_ne_zero.mpr hn : (n : ℂ) ≠ 0)] using h
  have hi := congrArg Complex.im he
  have hr := congrArg Complex.re he
  simp [pow_two, Complex.mul_im, Complex.mul_re] at hi hr
  by_contra hne
  have hf : b + 2 * a * z.re = 0 := by
    apply (mul_eq_zero.mp (show (b + 2 * a * z.re) * z.im = 0 by
      linear_combination hi)).resolve_right hne
  have hp := mul_nonpos_of_nonpos_of_nonneg ha (add_nonneg (sq_nonneg z.re) (sq_nonneg z.im))
  have heq : (n : ℝ) = a * (z.re ^ 2 + z.im ^ 2) := by
    linear_combination hr - z.re * hf
  exact hn'.not_ge (heq.trans_le hp)

/-- One approximating polynomial at each natural index, including the
harmless zeroth index. -/
private def approximant (F : Finset ℝ) (m : ℝ → ℕ) (b a : ℝ) (n : ℕ) : ℝ[X] :=
  (∏ t ∈ F, (1 - X * C t⁻¹) ^ m t) *
    (1 + (C b * X + C a * X ^ 2) * C (n : ℝ)⁻¹) ^ n

private theorem eval_approximant (F : Finset ℝ) (m : ℝ → ℕ) (b a : ℝ) (n : ℕ) (z : ℂ) :
    evalComplex (approximant F m b a n) z =
      Q F m z * (1 + ((b : ℂ) * z + (a : ℂ) * z ^ 2) / (n : ℂ)) ^ n := by
  simp [evalComplex, approximant, eval₂_finsetProd, eval₂_pow, eval₂_mul, Q,
    div_eq_mul_inv, -X_mul_C]

private theorem approximant_rooted (F : Finset ℝ) (m : ℝ → ℕ)
    (hn : ∀ t ∈ F, t ≠ 0) (b a : ℝ) (ha : a ≤ 0) (n : ℕ) :
    IsRealRooted (approximant F m b a n) := by
  constructor
  · intro he
    have hz := eval_approximant F m b a n 0
    simp [he, evalComplex, Q] at hz
  · intro z hz
    rw [eval_approximant] at hz
    rcases mul_eq_zero.mp hz with hq | he
    · unfold Q at hq
      obtain ⟨t, ht, he⟩ := Finset.prod_eq_zero_iff.mp hq
      have hw := (sub_eq_zero.mp (eq_zero_of_pow_eq_zero he)).symm
      rw [(div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr (hn _ ht))).mp hw]
      exact Complex.ofReal_im _
    · exact quadratic_root ha (eq_zero_of_pow_eq_zero he)

/-- The finite product retains all signed real roots with their given
multiplicities. No constraint is needed on the linear coefficient. -/
theorem approx_inLP (F : Finset ℝ) (m : ℝ → ℕ) (hn : ∀ t ∈ F, t ≠ 0)
    (b a : ℝ) (ha : a ≤ 0) :
    InLP (fun z : ℂ => Q F m z * Complex.exp (b * z + a * z ^ 2)) := by
  apply inLP_iff_locallyUniformly.mpr
  refine ⟨approximant F m b a, approximant_rooted F m hn b a ha, ?_⟩
  have he : (fun n => evalComplex (approximant F m b a n)) =
      fun n : ℕ => fun z : ℂ =>
        Q F m z * (1 + ((b : ℂ) * z + (a : ℂ) * z ^ 2) / (n : ℂ)) ^ n :=
    funext fun n => funext (eval_approximant F m b a n)
  rw [he]
  exact exponential_approximation (P := Q F m) (u := fun z => b * z + a * z ^ 2)
    (by unfold Q; fun_prop) (by fun_prop)

end
end NeonLean.L4
