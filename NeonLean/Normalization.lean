module

public import NeonLean.ZeroFactor

/-! V5 §2. Real translation, real scalar multiplication and normalization at
a nonvanishing real center. In particular, normalization is reversible in LP. -/

@[expose] public section

namespace NeonLean

open Filter Topology
noncomputable section

def translateScale (f : ℂ → ℂ) (a c : ℝ) (z : ℂ) : ℂ := c * f (z + a)

theorem IsRealEntire.translateScale {f : ℂ → ℂ} (hf : IsRealEntire f) (a c : ℝ) :
    IsRealEntire (NeonLean.translateScale f a c) := by
  constructor
  · exact differentiable_const _ |>.mul
      (hf.1.comp (show Differentiable ℂ (fun z : ℂ => z + a) by fun_prop))
  · intro x
    simp [NeonLean.translateScale, ← Complex.ofReal_add, Complex.mul_im, hf.2]

/-- Each occurrence of a scale contributes a square, as does each pair of
zeros at the origin. The scalar may have either sign. -/
theorem shiftedProduct_translateScale (bs : List ℝ) (r : ℕ) (f : ℂ → ℂ) (a c x : ℝ) :
    shiftedProduct bs r (translateScale f a c) x =
      fun w => ((c : ℂ) ^ 2) ^ (r + bs.length) * shiftedProduct bs r f (x + a) w := by
  funext w
  induction bs with
  | nil => simp [shiftedProduct, translateScale, mul_pow, pow_mul]
  | cons b bs ih =>
    rw [shiftedProduct_cons, shiftedProduct_cons, ih]
    have h₁ : (x : ℂ) + Complex.I * b * w + a = ↑(x + a) + Complex.I * b * w := by
      push_cast
      ring
    have h₂ : (x : ℂ) - Complex.I * b * w + a = ↑(x + a) - Complex.I * b * w := by
      push_cast
      ring
    simp only [translateScale, h₁, h₂, List.length_cons, Nat.add_succ]
    rw [pow_succ _ (r + bs.length)]
    ring

theorem TestNonneg.translateScale {bs : List ℝ} {r : ℕ} {f : ℂ → ℂ}
    (ht : TestNonneg bs r f) (a c : ℝ) : TestNonneg bs r (NeonLean.translateScale f a c) := by
  intro x n
  have h : cardonCoeff bs r (NeonLean.translateScale f a c) x n =
      (((c ^ 2) ^ (r + bs.length) : ℝ) : ℂ) * cardonCoeff bs r f (x + a) n := by
    unfold cardonCoeff
    rw [shiftedProduct_translateScale, iteratedDeriv_const_mul_field, mul_div_assoc,
      Complex.ofReal_pow, Complex.ofReal_pow]
  rw [h]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    (ht (x + a) n).2, zero_mul, mul_zero, sub_zero, add_zero, and_true]
  exact mul_nonneg (pow_nonneg (sq_nonneg _) _) (ht (x + a) n).1

private theorem eval_translated_poly (p : Polynomial ℝ) (a c : ℝ) (z : ℂ) :
    evalComplex (Polynomial.C c * p.comp (Polynomial.X + Polynomial.C a)) z =
      c * evalComplex p (z + a) := by
  simp [evalComplex, Polynomial.eval₂_comp]

private theorem translated_poly_realRooted {p : Polynomial ℝ} (hp : IsRealRooted p)
    (a : ℝ) {c : ℝ} (hc : c ≠ 0) :
    IsRealRooted (Polynomial.C c * p.comp (Polynomial.X + Polynomial.C a)) := by
  refine ⟨mul_ne_zero (by simpa using hc) (Polynomial.comp_X_add_C_ne_zero_iff.mpr hp.1), ?_⟩
  intro z hz
  rw [eval_translated_poly] at hz
  have h := hp.2 (z + a) ((mul_eq_zero.mp hz).resolve_left (by simpa using hc))
  simpa using h

theorem InLP.translateScale {f : ℂ → ℂ} (hf : InLP f) (a c : ℝ) :
    InLP (NeonLean.translateScale f a c) := by
  by_cases hc : c = 0
  · subst c
    rw [show NeonLean.translateScale f a 0 = (fun _ => 0) by
      funext z
      simp [NeonLean.translateScale]]
    exact inLP_zero
  obtain ⟨p, hp, hlim⟩ := inLP_iff_locallyUniformly.mp hf
  refine inLP_iff_locallyUniformly.mpr
    ⟨fun n => Polynomial.C c * (p n).comp (Polynomial.X + Polynomial.C a),
      fun n => translated_poly_realRooted (hp n) a hc, ?_⟩
  have hshift : Continuous (fun z : ℂ => z + a) := by fun_prop
  have hconst : TendstoLocallyUniformly (fun _ : ℕ => fun _ : ℂ => (c : ℂ))
      (fun _ : ℂ => (c : ℂ)) atTop :=
    tendsto_const_nhds.tendstoUniformly_const.tendstoLocallyUniformly
  exact (hconst.mul₀ (hlim.comp _ hshift) continuous_const
    (hf.isRealEntire.1.continuous.comp hshift)).congr fun n z =>
      (eval_translated_poly (p n) a c z).symm

theorem inLP_translateScale_iff (f : ℂ → ℂ) (a : ℝ) {c : ℝ} (hc : c ≠ 0) :
    InLP (translateScale f a c) ↔ InLP f := by
  have hinv : translateScale (translateScale f a c) (-a) c⁻¹ = f := by
    funext z
    simp [translateScale, hc]
  refine ⟨fun h => ?_, fun h => h.translateScale a c⟩
  rw [← hinv]
  exact h.translateScale (-a) c⁻¹

/-- Division by the value at a nonzero center is multiplication by a real
scalar. We keep that nonvanishing hypothesis explicit. -/
theorem normalize_at {bs : List ℝ} {r : ℕ} {f : ℂ → ℂ} (hf : IsRealEntire f)
    (ht : TestNonneg bs r f) {a : ℝ} (ha : f a ≠ 0) :
    let g := fun z : ℂ => f (z + a) / f a
    IsRealEntire g ∧ g 0 = 1 ∧ TestNonneg bs r g ∧ (InLP g ↔ InLP f) := by
  have hreal : ((f a).re : ℂ) = f a := Complex.ext rfl (hf.2 a).symm
  have hn : (f a).re ≠ 0 := fun hz => ha (by rw [← hreal, hz, Complex.ofReal_zero])
  have he : (fun z : ℂ => f (z + a) / f a) = translateScale f a (f a).re⁻¹ := by
    funext z
    rw [translateScale, Complex.ofReal_inv, hreal, div_eq_mul_inv, mul_comm]
  dsimp only
  refine ⟨?_, by simp [ha], ?_, ?_⟩
  · rw [he]
    exact hf.translateScale _ _
  · rw [he]
    exact ht.translateScale _ _
  · rw [he]
    exact inLP_translateScale_iff f a (inv_ne_zero hn)

theorem exists_normalization {bs : List ℝ} {r : ℕ} {f : ℂ → ℂ}
    (hf : IsRealEntire f) (hn : f ≠ 0) (ht : TestNonneg bs r f) :
    ∃ g : ℂ → ℂ, IsRealEntire g ∧ g 0 = 1 ∧ TestNonneg bs r g ∧ (InLP g ↔ InLP f) := by
  obtain ⟨a, ha⟩ := (eventually_real_nonzero hf.1 hn 0).exists
  exact ⟨_, normalize_at hf ht ha⟩

end
end NeonLean
