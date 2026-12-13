module

public import NeonLean

@[expose] public section

/-! Rotated finite-scale inequalities. The real part of the lift samples only the
open right half-plane, so every logarithm used here is finite. -/
namespace NeonLean.L3
open Recurrence
open scoped ComplexConjugate

/-- The normalization, positive-height monotonicity and circle comparison
for a rotated profile. Each list occurrence contributes one summand. -/
structure Inequalities (bs : List ℝ) (G : ℂ → ℂ) (m : ℝ) : Prop where
  mass : 2 * (bs.map (fun b : ℝ => (G b).re)).sum = m
  vertical : ∀ (x y t : ℝ), 0 < y → y ≤ t →
    (bs.map (fun b : ℝ => (G (↑b * ↑y - Complex.I * ↑x)).re)).sum ≤
    (bs.map (fun b : ℝ => (G (↑b * ↑t - Complex.I * ↑x)).re)).sum
  circle : ∀ (x : ℝ) (w : ℂ), 0 < w.re →
    (bs.map (fun b : ℝ => (G (↑b * w - Complex.I * ↑x)).re +
      (G (↑b * (star w) - Complex.I * ↑x)).re)).sum ≤
    2 * (bs.map (fun b : ℝ => (G (↑b * ↑‖w‖ - Complex.I * ↑x)).re)).sum

variable {bs : List ℝ} {f G : ℂ → ℂ} {r : ℝ}

private theorem rotated_re (hre : ∀ w : ℂ, 0 < w.re →
    (G w).re = Real.log ‖f (Complex.I * w)‖)
    (hr : 0 < r) (x : ℝ) {w : ℂ} (hw : 0 < w.re) {b : ℝ} (hb : 0 < b) :
    (G (r * (↑b * w - Complex.I * ↑x))).re =
      Real.log ‖f (↑(r*x) + Complex.I * b * (r * w))‖ := by
  have hpos : 0 < ((r : ℂ) * (↑b * w - Complex.I * ↑x)).re := by
    simpa using mul_pos hr (mul_pos hb hw)
  have he : Complex.I * ((r : ℂ) * (↑b * w - Complex.I * ↑x)) =
      ↑(r*x) + Complex.I * b * (r * w) := by
    apply Complex.ext <;> simp <;> ring
  rw [hre _ hpos, he]

private theorem rotated_vertical (h : EvenTest bs f)
    (hre : ∀ w : ℂ, 0 < w.re → (G w).re = Real.log ‖f (Complex.I * w)‖)
    (hr : 0 < r) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    (bs.map (fun b : ℝ => (G (r * (↑b * ↑y - Complex.I * ↑x))).re)).sum =
      verticalSum bs f (r*x) (r*y) := by
  unfold verticalSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  rw [rotated_re hre hr x (w := y) hy (h.admissible.2 b hb), point, Complex.ofReal_mul r y]

private theorem rotated_pair (h : EvenTest bs f)
    (hre : ∀ w : ℂ, 0 < w.re → (G w).re = Real.log ‖f (Complex.I * w)‖)
    (hr : 0 < r) (x : ℝ) {w : ℂ} (hw : 0 < w.re) (cs : List ℝ)
    (hc : ∀ b ∈ cs, 0 < b) :
    logModulus (shiftedProduct cs 0 f (r*x)) (r * w) =
      (((cs.map (fun b : ℝ => (G (r * (↑b * w - Complex.I * ↑x))).re +
        (G (r * (↑b * (star w) - Complex.I * ↑x))).re)).sum : ℝ) : EReal) := by
  rw [logModulus_shiftedProduct]
  induction cs with
  | nil => simp
  | cons b cs ih =>
    have hb := hc b (by simp)
    have hn (z : ℂ) (hz : 0 < z.re) : f (↑(r*x) + Complex.I * b * (r * z)) ≠ 0 := by
      apply nonzero_upper h.test h.admissible h.entire h.normalized
      simpa using mul_pos hb (mul_pos hr hz)
    have hw' : 0 < (conj w).re := hw
    have he : logModulus f (↑(r*x) - Complex.I * b * (r * w)) =
        logModulus f (↑(r*x) + Complex.I * b * (r * conj w)) := by
      have eq : ↑(r*x) - Complex.I * b * (r * w) =
          conj (↑(r*x) + Complex.I * b * (r * conj w)) := by simp [sub_eq_add_neg]
      unfold logModulus
      rw [eq, ← h.entire.conj_apply, Complex.norm_conj]
    simp only [List.map_cons, List.sum_cons, EReal.coe_add]
    rw [ih (fun c hh => hc c (List.mem_cons_of_mem _ hh)), he,
      logModulus_of_ne_zero (hn w hw), logModulus_of_ne_zero (hn _ hw'),
      rotated_re hre hr x hw hb, ← starRingEnd_apply, rotated_re hre hr x hw' hb]

/-- All three tests at an arbitrary positive radius. Both complex shifts
are evaluated using the right half-plane, by conjugating the second one. -/
theorem lift_tests (h : EvenTest bs f)
    (hre : ∀ w : ℂ, 0 < w.re → (G w).re = Real.log ‖f (Complex.I * w)‖)
    (r : ℝ) (hr : 0 < r) :
    Inequalities bs (fun w => G (r * w)) (axisGrowth bs f r) := by
  constructor
  · have e := rotated_vertical h hre hr 0 zero_lt_one
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, sub_zero] at e
    rw [e]
    have he := verticalSum_log h.test h.admissible h.entire h.normalized 0 hr
    have hp := h.test.axis_norm_ge_one h.entire.1 h.normalized hr.le
    rw [logModulus_of_ne_zero (norm_pos_iff.mp (zero_lt_one.trans_le hp))] at he
    exact EReal.coe_injective he.symm
  · intro x y t hy ht
    rw [rotated_vertical h hre hr x hy, rotated_vertical h hre hr x (hy.trans_le ht)]
    exact verticalSum_mono h.test h.admissible h.entire h.normalized _
      (mul_pos hr hy) (mul_le_mul_of_nonneg_left ht hr.le)
  · intro x w hw
    have hw' : 0 < ‖w‖ := hw.trans_le (Complex.re_le_norm _)
    have he := h.test.logModulus_le h.entire (r*x) (r * w)
    rw [← logModulus_shiftedProduct, ← logModulus_shiftedProduct_real bs h.entire,
      rotated_pair h hre hr x hw bs h.admissible.2, norm_mul, Complex.norm_of_nonneg hr.le,
      verticalSum_log h.test h.admissible h.entire h.normalized _ (mul_pos hr hw'),
      EReal.coe_le_coe_iff] at he
    rw [rotated_vertical h hre hr x hw']
    exact he

end NeonLean.L3
