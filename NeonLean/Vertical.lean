module

public import NeonLean.RealZeros
public import NeonLean.LogModulus

/-! V5 (2.5). Differentiate the monotone weighted sum on the open positive
ray. The real logarithm is used only after proving nonvanishing there. -/

@[expose] public section

namespace NeonLean
noncomputable section

theorem TestNonneg.upper_nonzero {bs : List ℝ} {f : ℂ → ℂ}
    (ht : TestNonneg bs 0 f) (hb : Admissible bs) (hf : IsRealEntire f) (hn : f ≠ 0)
    (x : ℝ) {t : ℝ} (h : 0 < t) : f (x + Complex.I * t) ≠ 0 := by
  intro he
  have hi := ht.real_zeros hb hf hn he
  exact h.ne' (by simpa using hi)

private theorem vertical_sum_finite {f : ℂ → ℂ} (x : ℝ)
    (hn : ∀ t : ℝ, 0 < t → f (x + Complex.I * t) ≠ 0) (bs : List ℝ)
    (hb : ∀ b ∈ bs, 0 < b) (y : ℝ) (hy : 0 < y) :
    (bs.map (fun b : ℝ => logModulus f (x + Complex.I * b * y))).sum =
      ((bs.map (fun b : ℝ => Real.log ‖f (x + Complex.I * (↑(b * y) : ℂ))‖)).sum : EReal) := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have he := hn (b * y) (mul_pos (hb b (by simp)) hy)
    simp only [List.map_cons, List.sum_cons, EReal.coe_add]
    rw [ih (fun a ha => hb a (List.mem_cons_of_mem _ ha)), mul_assoc Complex.I,
      ← Complex.ofReal_mul, logModulus_of_ne_zero he]

private theorem scaled_sum_hasDerivAt (u : ℝ → ℝ)
    (hu : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ u t) (bs : List ℝ)
    (hb : ∀ b ∈ bs, 0 < b) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t => (bs.map (fun b => u (b * t))).sum)
      (bs.map (fun b => b * deriv u (b * y))).sum y := by
  induction bs with
  | nil => simpa using (hasDerivAt_const y (0 : ℝ))
  | cons b bs ih =>
    have hd : HasDerivAt (fun t : ℝ => b * t) b y := by
      simpa using (hasDerivAt_id' y).const_mul b
    have he := (hu (b * y) (mul_pos (hb b (by simp)) hy)).hasDerivAt.scomp y hd
    simp only [List.map_cons, List.sum_cons]
    exact he.add (ih (fun a ha => hb a (List.mem_cons_of_mem _ ha)))

/-- The full list counts repetitions. Moving every below-maximum term to
the right gives the form of (2.5) with the largest scale isolated. -/
theorem TestNonneg.vertical_deriv_nonneg {bs : List ℝ} {f : ℂ → ℂ}
    (ht : TestNonneg bs 0 f) (hb : Admissible bs) (hf : IsRealEntire f) (hn : f ≠ 0)
    (x : ℝ) {y : ℝ} (hy : 0 < y) :
    0 ≤ (bs.map (fun b : ℝ =>
      b * deriv (fun t : ℝ => Real.log ‖f (x + Complex.I * t)‖) (b * y))).sum := by
  let u := fun t : ℝ => Real.log ‖f (x + Complex.I * t)‖
  let U := fun t : ℝ => (bs.map (fun b => u (b * t))).sum
  have hne (t : ℝ) (h : 0 < t) := ht.upper_nonzero hb hf hn x h
  have hd (t : ℝ) (h : 0 < t) : DifferentiableAt ℝ u t := by
    have hd' : DifferentiableAt ℝ (fun s : ℝ => f (x + Complex.I * s)) t :=
      (hf.1.restrictScalars ℝ).differentiableAt.comp t
        (show DifferentiableAt ℝ (fun s : ℝ => (x : ℂ) + Complex.I * s) t by fun_prop)
    exact (hd'.norm ℝ (hne t h)).log (norm_ne_zero_iff.mpr (hne t h))
  have he (t : ℝ) (h : 0 < t) :
      logModulus (shiftedProduct bs 0 f x) t = ((2 * U t : ℝ) : EReal) := by
    have two : ((2 : ℝ) : EReal) = 2 := by
      rw [← one_add_one_eq_two, EReal.coe_add, EReal.coe_one, one_add_one_eq_two]
    rw [logModulus_shiftedProduct_real bs hf, vertical_sum_finite x hne bs hb.2 t h,
      EReal.coe_mul, two]
  have hm : MonotoneOn U (Set.Ioi 0) := by
    intro a ha b hb' hab
    have hj := (testNonneg_iff_jet bs 0 f).mp ht x
    have h := hj.disk (shiftedProduct_differentiable bs 0 hf.1 x) a b
      (by rw [Complex.norm_of_nonneg (le_of_lt ha)]; exact hab)
    have hlog : logModulus (shiftedProduct bs 0 f x) a ≤ logModulus (shiftedProduct bs 0 f x) b :=
      ENNReal.log_monotone (ENNReal.ofReal_le_ofReal (h.trans (Complex.re_le_norm _)))
    rw [he a ha, he b hb', EReal.coe_le_coe_iff] at hlog
    exact le_of_mul_le_mul_left hlog zero_lt_two
  have hder : 0 ≤ derivWithin U (Set.Ioi 0) y := hm.derivWithin_nonneg
  rw [derivWithin_of_isOpen isOpen_Ioi hy] at hder
  exact hder.trans_eq (scaled_sum_hasDerivAt u hd bs hb.2 hy).deriv

end
end NeonLean
