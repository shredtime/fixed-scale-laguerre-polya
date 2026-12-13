module

public import NeonLean.Statement

@[expose] public section

/-! Elementary identities for the fixed test. Nothing here assumes growth or excludes zeros. -/
namespace NeonLean

theorem shiftedProduct_cons (b : ℝ) (bs : List ℝ) (r : ℕ) (f : ℂ → ℂ) (x : ℝ) (w : ℂ) :
    shiftedProduct (b :: bs) r f x w =
    (f (x + Complex.I * b * w) * f (x - Complex.I * b * w)) * shiftedProduct bs r f x w := by
  simp only [shiftedProduct, List.map_cons, List.prod_cons]
  ac_rfl

theorem shiftedProduct_differentiable (bs : List ℝ) (r : ℕ) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (x : ℝ) : Differentiable ℂ (shiftedProduct bs r f x) := by
  induction bs with
  | nil =>
    change Differentiable ℂ (fun _ : ℂ => f x ^ (2 * r) * (1 : ℂ))
    exact differentiable_const _
  | cons b bs ih =>
    rw [show shiftedProduct (b :: bs) r f x = _ from funext (shiftedProduct_cons b bs r f x)]
    refine Differentiable.mul (Differentiable.mul ?_ ?_) ih
    · exact hf.comp (show Differentiable ℂ (fun w : ℂ => (x : ℂ) + Complex.I * b * w) by fun_prop)
    · exact hf.comp (show Differentiable ℂ (fun w : ℂ => (x : ℂ) - Complex.I * b * w) by fun_prop)

theorem shiftedProduct_even (bs : List ℝ) (r : ℕ) (f : ℂ → ℂ) (x : ℝ) :
    Function.Even (shiftedProduct bs r f x) := by
  intro w
  induction bs with
  | nil => simp [shiftedProduct]
  | cons b bs ih =>
    rw [shiftedProduct_cons, shiftedProduct_cons, ih, mul_neg, ← sub_eq_add_neg, sub_neg_eq_add,
      mul_comm (f ((x : ℂ) - _))]

theorem shiftedProduct_mul (bs : List ℝ) (r : ℕ) (f g : ℂ → ℂ) (x : ℝ) :
    shiftedProduct bs r (f * g) x = shiftedProduct bs r f x * shiftedProduct bs r g x := by
  funext w
  induction bs with
  | nil => simp [shiftedProduct, mul_pow]
  | cons b bs ih =>
    simp only [shiftedProduct_cons, Pi.mul_apply] at ih ⊢
    rw [ih]
    ac_rfl

theorem shiftedProduct_zeroFactor (bs : List ℝ) (r : ℕ) (f : ℂ → ℂ) (x : ℝ) :
    shiftedProduct bs r f x = fun w => f x ^ (2 * r) * shiftedProduct bs 0 f x w := by
  funext w
  simp [shiftedProduct]

theorem shiftedProduct_append (bs cs : List ℝ) (r s : ℕ) (f : ℂ → ℂ) (x : ℝ) :
    shiftedProduct (bs ++ cs) (r+s) f x =
      shiftedProduct bs r f x * shiftedProduct cs s f x := by
  funext w
  simp only [shiftedProduct, List.map_append, List.prod_append, Pi.mul_apply, mul_add, pow_add]
  ac_rfl

theorem shiftedProduct_scale (bs : List ℝ) (r : ℕ) (f : ℂ → ℂ) (x c : ℝ) :
    shiftedProduct (bs.map (· * c)) r f x =
      fun w => shiftedProduct bs r f x ((c : ℂ) * w) := by
  funext w
  simp [shiftedProduct, Function.comp_def, mul_assoc]

theorem shiftedProduct_reflect (bs : List ℝ) (r : ℕ) (f : ℂ → ℂ) (x : ℝ) :
    shiftedProduct bs r (fun z => f (-z)) x = shiftedProduct bs r f (-x) := by
  funext w
  have e := shiftedProduct_even bs r f (-x) w
  rw [← e]
  simp [shiftedProduct, sub_eq_add_neg, add_comm]

theorem shiftedProduct_symm (bs : List ℝ) (r : ℕ) (f : ℂ → ℂ) (x : ℝ) :
    shiftedProduct bs r (fun z => f z * f (-z)) x =
      shiftedProduct bs r f x * shiftedProduct bs r f (-x) := by
  exact (shiftedProduct_mul bs r f (fun z => f (-z)) x).trans
    (congrArg (shiftedProduct bs r f x * ·) (shiftedProduct_reflect bs r f x))

end NeonLean
