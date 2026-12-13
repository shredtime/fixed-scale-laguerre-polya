module

public import NeonLean.ScaleMeans
public import NeonLean.ScaleGap

@[expose] public section

/-! The axis quantity in V5 (2.6). Rotation of the even test product
accounts for the factor of two in both comparisons. -/
namespace NeonLean
open Metric Comparison Recurrence
noncomputable section

def axisGrowth (bs : List ℝ) (f : ℂ → ℂ) (R : ℝ) : ℝ :=
  Real.log ‖shiftedProduct bs 0 f 0 R‖

variable {bs : List ℝ} {f : ℂ → ℂ} {R : ℝ}

theorem Recurrence.EvenTest.axis_properties (h : EvenTest bs f) :
    axisGrowth bs f 0 = 0 ∧ ContinuousOn (axisGrowth bs f) (Set.Ici 0) ∧
      MonotoneOn (axisGrowth bs f) (Set.Ici 0) ∧
      ∀ t : ℝ, 0 ≤ t → 0 ≤ axisGrowth bs f t ∧
        axisGrowth bs f t = Real.log (shiftedProduct bs 0 f 0 t).re := by
  obtain ⟨ha, hb, hc, hd⟩ := h.test.axis_properties h.entire h.normalized
  exact ⟨ha, hb, hc, fun t ht => ⟨(hd t ht).1, (hd t ht).2.1⟩⟩

/-- The logarithm of the rotated product is twice the sum, wherever the
factors are nonzero. The first conjunct proves that taking logs there is valid. -/
theorem Comparison.rotated_log (he : Function.Even f) (w : ℂ)
    (hn : ∀ b ∈ bs, f ((b : ℂ) * (Complex.I * w)) ≠ 0) :
    shiftedProduct bs 0 f 0 w ≠ 0 ∧
      Real.log ‖shiftedProduct bs 0 f 0 w‖ = 2 * scaleLog bs f (Complex.I * w) := by
  induction bs with
  | nil => simp [shiftedProduct, scaleLog]
  | cons b bs ih =>
    have hb := hn b (by simp)
    obtain ⟨hn', heq⟩ := ih (fun c hc => hn c (List.mem_cons_of_mem _ hc))
    rw [shiftedProduct_cons, Complex.ofReal_zero, zero_add, zero_sub, he,
      show Complex.I * (b : ℂ) * w = (b : ℂ) * (Complex.I * w) by ring]
    refine ⟨mul_ne_zero (mul_ne_zero hb hb) hn', ?_⟩
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (mul_ne_zero hb hb))
      (norm_ne_zero_iff.mpr hn'), norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hb)
      (norm_ne_zero_iff.mpr hb), heq]
    simp only [scaleLog, List.map_cons, List.sum_cons]
    ring

/-- For the selected comparison circle we will only need points avoiding
the zeros of all the dilates. No finite pointwise value at a zero is used. -/
theorem Recurrence.EvenTest.scaleLog_le_axis (h : EvenTest bs f) {z : ℂ}
    (hz : ‖z‖ ≤ R) (hn : ∀ b ∈ bs, f ((b : ℂ) * z) ≠ 0) :
    scaleLog bs f z ≤ axisGrowth bs f R / 2 := by
  let w := -(Complex.I * z)
  have he : Complex.I * w = z := by
    unfold w
    rw [mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]
  have hjet := (testNonneg_iff_jet bs 0 f).mp h.test 0
  have hu := (hjet.disk (shiftedProduct_differentiable bs 0 h.entire.1 0) w R
    (by simpa [w] using hz)).trans (Complex.re_le_norm _)
  obtain ⟨hp, hlog⟩ := rotated_log (bs := bs) h.even w (by rw [he]; exact hn)
  have hh := Real.log_le_log (norm_pos_iff.mpr hp) hu
  rw [hlog, he] at hh
  unfold axisGrowth
  linarith only [hh]

theorem Comparison.scaleLog_upper (hf : Differentiable ℂ f) (h0 : f 0 = 1)
    (hp : ∀ b ∈ bs, 0 < b) (hle : ∀ b ∈ bs, b ≤ 1)
    (hR : 0 < R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    scaleLog bs f z ≤ (bs.length : ℝ) * maxLog f R := by
  induction bs with
  | nil => simp [scaleLog]
  | cons b bs ih =>
    have hi := ih (fun c hc => hp c (List.mem_cons_of_mem _ hc))
      (fun c hc => hle c (List.mem_cons_of_mem _ hc))
    have hb := maxLog_bound hf h0 hR (mem_closedBall_zero_iff.mp
      (scale_disk (hp b (by simp)) (hle b (by simp)) (mem_closedBall_zero_iff.mpr hz)))
    simp only [scaleLog, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one] at *
    linarith only [hb, hi]

/-- The other inequality in V5 (4.1), with S₀ counting every occurrence. -/
theorem Recurrence.EvenTest.axis_le_maxLog (h : EvenTest bs f) (hR : 0 < R) :
    axisGrowth bs f R ≤ 2 * (bs.length : ℝ) * maxLog f R := by
  have hn : ∀ b ∈ bs, f ((b : ℂ) * (Complex.I * R)) ≠ 0 := by
    intro b hb
    apply nonzero_upper h.test h.admissible h.entire h.normalized
    simpa using mul_pos (h.admissible.2 b hb) hR
  have hz : ‖Complex.I * (R : ℂ)‖ ≤ R := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_of_nonneg hR.le]
  unfold axisGrowth
  rw [(rotated_log h.even R hn).2, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (scaleLog_upper h.entire.1 h.normalized h.admissible.2 h.le_one hR hz) zero_le_two

end
end NeonLean
