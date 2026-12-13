module

public import NeonLean.L4.Base

@[expose] public section

/-! Finite-prefix sign from the positive scale average. A linear majorant
for the finite logarithmic sum eliminates the need for a limit in height. -/
namespace NeonLean.L4

open Comparison Recurrence

private theorem log_square_bound (a : ℝ) : Real.log (1 + a ^ 2) ≤ 2 * |a| := by
  calc
    _ ≤ Real.log ((1 + |a|) ^ 2) := by
      apply Real.log_le_log (by positivity)
      nlinarith [sq_abs a, abs_nonneg a]
    _ = 2 * Real.log (1 + |a|) := by rw [Real.log_pow]; norm_num
    _ ≤ 2 * |a| := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + |a|)]

private theorem axis_bound {ψ : ℂ → ℂ} {D C : ℝ}
    (h : ∀ y : ℝ, 0 < y → Real.log ‖ψ (Complex.I * y)‖ ≤ -D * y ^ 2 + C * y)
    (bs : List ℝ) (hb : ∀ b ∈ bs, 0 < b) {s : ℝ} (hs : 0 < s) :
    scaleLog bs ψ (Complex.I * s) ≤
      -D * scaleMoment bs 2 * s ^ 2 + C * scaleMoment bs 1 * s := by
  induction bs with
  | nil => simp [scaleLog, scaleMoment]
  | cons b bs ih =>
    have h1 := h (b * s) (mul_pos (hb b (by simp)) hs)
    rw [Complex.ofReal_mul, show Complex.I * (↑b * ↑s) = ↑b * (Complex.I * ↑s) by ring] at h1
    have h2 := ih (fun a ha => hb a (List.mem_cons_of_mem b ha))
    simp only [scaleLog, scaleMoment, List.map_cons, List.sum_cons, pow_one] at h2 ⊢
    exact (add_le_add h1 h2).trans_eq (by ring)

/-- Strictly positive quadratic damping along the imaginary axis would
force the entire scale sum to be negative at a large common height. Only
the nonnegativity of the sum is used. -/
theorem sign_of_axis {bs : List ℝ} {ψ : ℂ → ℂ} (h : EvenTest bs ψ)
    (F : Finset ℝ) (m : ℝ → ℕ) (x D : ℝ)
    (hu : ∀ y : ℝ, Real.log ‖ψ (Complex.I * y)‖ ≤ -D * y ^ 2 +
      ∑ t ∈ F, (m t : ℝ) * Real.log (1 + y ^ 2 / (t - x) ^ 2)) : D ≤ 0 := by
  let C := ∑ t ∈ F, (m t : ℝ) * (2 / |t - x|)
  have hlin (y : ℝ) (hy : 0 < y) : Real.log ‖ψ (Complex.I * y)‖ ≤ -D * y ^ 2 + C * y := by
    refine (hu y).trans (add_le_add le_rfl ?_)
    unfold C
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun t _ => ?_)
    rw [← div_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((log_square_bound _).trans_eq ?_) (Nat.cast_nonneg _)
    rw [abs_div, abs_of_pos hy]
    ring
  by_contra! hD
  have hpos := mul_pos hD (scaleMoment_pos h.admissible 2)
  obtain ⟨s, hs⟩ := exists_gt (max 0 (C * scaleMoment bs 1 / (D * scaleMoment bs 2)))
  obtain ⟨hs0, hs'⟩ := max_lt_iff.mp hs
  have hneg := mul_lt_mul_of_pos_right ((div_lt_iff₀ hpos).mp hs') hs0
  have hb := axis_bound hlin bs h.admissible.2 hs0
  have hn : ∀ b ∈ bs, ψ ((b : ℂ) * (Complex.I * s)) ≠ 0 := by
    intro b hmem
    apply nonzero_upper h.test h.admissible h.entire h.normalized
    simpa using mul_pos (h.admissible.2 b hmem) hs0
  have ha := (h.axis_properties.2.2.2 s hs0.le).1
  rw [axisGrowth, (rotated_log h.even _ hn).2] at ha
  linarith only [ha, hb, hneg]

end NeonLean.L4
