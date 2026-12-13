module

public import NeonLean.Taylor
public import NeonLean.Ray

@[expose] public section

/-! V5 §2, equation (2.4). The extended log modulus takes the value
negative infinity at a zero. Sums over the list count every occurrence. -/
namespace NeonLean

open scoped ComplexConjugate

/-- The pointwise log modulus, including zeros. -/
noncomputable def logModulus (f : ℂ → ℂ) (z : ℂ) : EReal :=
  ENNReal.log (ENNReal.ofReal ‖f z‖)

theorem logModulus_eq_bot_iff (f : ℂ → ℂ) (z : ℂ) :
    logModulus f z = ⊥ ↔ f z = 0 := by
  rw [logModulus, ENNReal.log_eq_bot_iff, ENNReal.ofReal_eq_zero, norm_le_zero_iff]

theorem logModulus_of_ne_zero {f : ℂ → ℂ} {z : ℂ} (hz : f z ≠ 0) :
    logModulus f z = (Real.log ‖f z‖ : EReal) :=
  ENNReal.log_ofReal_of_pos (norm_pos_iff.mpr hz)

theorem logModulus_ne_top (f : ℂ → ℂ) (z : ℂ) : logModulus f z ≠ ⊤ := by
  rw [logModulus, Ne, ENNReal.log_eq_top_iff]
  exact ENNReal.ofReal_ne_top

/-- The reduced product omits the zero-root factor. No nonvanishing is needed. -/
theorem logModulus_shiftedProduct (bs : List ℝ) (f : ℂ → ℂ) (x : ℝ) (w : ℂ) :
    logModulus (shiftedProduct bs 0 f x) w =
      (bs.map (fun b : ℝ => logModulus f (x + Complex.I * b * w) +
        logModulus f (x - Complex.I * b * w))).sum := by
  induction bs with
  | nil => simp [logModulus, shiftedProduct]
  | cons b bs ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    unfold logModulus
    rw [shiftedProduct_cons, norm_mul, ENNReal.ofReal_mul (norm_nonneg _),
      ENNReal.log_mul_add, norm_mul, ENNReal.ofReal_mul (norm_nonneg _),
      ENNReal.log_mul_add]

/-- On the real ray the paired logarithms agree, even at a common zero. -/
theorem logModulus_shiftedProduct_real (bs : List ℝ) {f : ℂ → ℂ}
    (hf : IsRealEntire f) (x y : ℝ) :
    logModulus (shiftedProduct bs 0 f x) y =
      2 * (bs.map (fun b : ℝ => logModulus f (x + Complex.I * b * y))).sum := by
  have hpair (b : ℝ) : logModulus f (x - Complex.I * b * y) =
      logModulus f (x + Complex.I * b * y) := by
    have he : conj ((x : ℂ) + Complex.I * b * y) = x - Complex.I * b * y := by
      simp [sub_eq_add_neg]
    rw [← he]
    unfold logModulus
    rw [← hf.conj_apply, Complex.norm_conj]
  have htwo (t : EReal) : 2 * t = t + t := by
    simpa only [EReal.nsmul_eq_mul, Nat.cast_ofNat] using (two_nsmul t)
  rw [logModulus_shiftedProduct, htwo]
  simp only [hpair]
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ac_rfl

/-- V5 (2.4) with multiplicities expanded. Apply to the symmetrized input
after proving the reduced test. Neither side is required to be finite. -/
theorem TestNonneg.logModulus_le {bs : List ℝ} {f : ℂ → ℂ}
    (ht : TestNonneg bs 0 f) (hf : IsRealEntire f) (x : ℝ) (w : ℂ) :
    (bs.map (fun b : ℝ => logModulus f (x + Complex.I * b * w) +
      logModulus f (x - Complex.I * b * w))).sum ≤
      2 * (bs.map (fun b : ℝ => logModulus f (x + Complex.I * b * ‖w‖))).sum := by
  rw [← logModulus_shiftedProduct, ← logModulus_shiftedProduct_real bs hf x ‖w‖]
  have hj := (testNonneg_iff_jet bs 0 f).mp ht x
  have h := hj.disk (shiftedProduct_differentiable bs 0 hf.1 x) w ‖w‖ le_rfl
  exact ENNReal.log_monotone (ENNReal.ofReal_le_ofReal (h.trans (Complex.re_le_norm _)))

theorem shiftedProduct_origin_of_normalized (bs : List ℝ) {f : ℂ → ℂ} (h₀ : f 0 = 1) :
    shiftedProduct bs 0 f 0 0 = 1 := by
  induction bs with
  | nil => simp [shiftedProduct]
  | cons b bs ih => rw [shiftedProduct_cons]; simp [h₀, ih]

/-- A normalized input gives a nonzero reduced product along the entire
nonnegative ray at center zero, with a uniform lower bound of one. -/
theorem TestNonneg.axis_norm_ge_one {bs : List ℝ} {f : ℂ → ℂ}
    (ht : TestNonneg bs 0 f) (hf : Differentiable ℂ f) (h₀ : f 0 = 1)
    {y : ℝ} (hy : 0 ≤ y) : 1 ≤ ‖shiftedProduct bs 0 f 0 y‖ := by
  have hj := (testNonneg_iff_jet bs 0 f).mp ht 0
  have hd := shiftedProduct_differentiable bs 0 hf 0
  have h := hj.disk hd 0 y (by simpa using hy)
  rw [shiftedProduct_origin_of_normalized bs h₀, norm_one] at h
  exact h.trans (Complex.re_le_norm _)

/-- V5 (2.6). On the normalized ray the scalar logarithm is finite.
Its comparison with the extended logarithms retains all multiplicities. -/
theorem TestNonneg.axis_properties {bs : List ℝ} {f : ℂ → ℂ}
    (ht : TestNonneg bs 0 f) (hf : IsRealEntire f) (h₀ : f 0 = 1) :
    let Φ : ℝ → ℝ := fun y => Real.log ‖shiftedProduct bs 0 f 0 y‖
    Φ 0 = 0 ∧ ContinuousOn Φ (Set.Ici 0) ∧ MonotoneOn Φ (Set.Ici 0) ∧
      ∀ y : ℝ, 0 ≤ y → 0 ≤ Φ y ∧ Φ y = Real.log (shiftedProduct bs 0 f 0 y).re ∧
        (Φ y : EReal) = 2 * (bs.map (fun b : ℝ => logModulus f (Complex.I * b * y))).sum := by
  let g := shiftedProduct bs 0 f 0
  have hd : Differentiable ℂ g := shiftedProduct_differentiable bs 0 hf.1 0
  have hj : PositiveJet g := (testNonneg_iff_jet bs 0 f).mp ht 0
  have hp (y : ℝ) (hy : 0 ≤ y) : 0 < ‖g y‖ :=
    lt_of_lt_of_le zero_lt_one (ht.axis_norm_ge_one hf.1 h₀ hy)
  have hr (y : ℝ) (hy : 0 ≤ y) : (g y).re = ‖g y‖ :=
    le_antisymm (Complex.re_le_norm _) (hj.disk hd y y (Complex.norm_of_nonneg hy).le)
  refine ⟨?_, ?_, ?_, fun y hy => ⟨Real.log_nonneg (ht.axis_norm_ge_one hf.1 h₀ hy), ?_, ?_⟩⟩
  · simp only [Complex.ofReal_zero, shiftedProduct_origin_of_normalized bs h₀,
      norm_one, Real.log_one]
  · exact (hd.continuous.comp Complex.continuous_ofReal).norm.continuousOn.log
      (fun y hy => (hp y hy).ne')
  · intro a ha b hb hab
    exact Real.log_le_log (hp a ha)
      ((hj.disk hd a b ((Complex.norm_of_nonneg ha).le.trans hab)).trans (Complex.re_le_norm _))
  · exact congrArg Real.log (hr y hy).symm
  · have h := logModulus_shiftedProduct_real bs hf 0 y
    rw [logModulus_of_ne_zero (norm_pos_iff.mp (hp y hy))] at h
    simpa only [Complex.ofReal_zero, zero_add] using h

end NeonLean
