module

public import NeonLean.AreaBounds
public import NeonLean.Harnack
public import NeonLean.ScaleGap
public import NeonLean.TubeGeometry

@[expose] public section

/-! L1 alternative to V5 §3. Transfer a lower bound at an interior height to a
tube, then apply Harnack to the logarithm plus a constant. No gradient is used. -/
namespace NeonLean.Recurrence
open Metric InnerProductSpace
noncomputable section

def offset (bs : List ℝ) (d : ℝ) : ℝ := (bs.length : ℝ) * (((1-2*d)/d)^2 + 1)

theorem offset_nonneg (bs : List ℝ) (d : ℝ) : 0 ≤ offset bs d := by
  unfold offset
  positivity

variable {bs : List ℝ} {f : ℂ → ℂ} {d R : ℝ}

/-- At the reference height R/4 each sufficiently small closed disk lies
in the upper half-plane and in the contracted disk. -/
theorem EvenTest.anchor_lower (h : EvenTest bs f) (hd : Gap bs d)
    (hr : 0 < R) {x : ℝ} (hx : |x| ≤ d*R) {b : ℝ} (hb : b ∈ bs) :
    -(((1-2*d)/d)^2 * maxLog f ((1-2*d)*R)) ≤ Real.log ‖f (point b x (R/4))‖ := by
  obtain ⟨hc, hi⟩ := anchor_geometry hd.pos hd.small hr (hd.lower b hb) (h.le_one b hb) hx
  have hQ := mul_pos hd.inner_pos hr
  have hm := maxLog_nonneg h.entire.1 h.normalized hQ
  have he := disk_log_lower h.entire.1 h.normalized (mul_pos hd.pos hr) hQ hc hm
    (fun w hw => maxLog_bound h.entire.1 h.normalized hQ
      (by simpa only [mem_ball, dist_zero_right] using (show dist w 0 < _ from hw).le))
    (fun w hw => nonzero_upper h.test h.admissible h.entire h.normalized (hi w hw))
  rwa [mul_div_mul_right _ _ hr.ne', neg_mul] at he

/-- At the top scale isolate a single term only when it is negative.
Then every repeated copy of the top term is also bounded above by M. -/
theorem EvenTest.tube_nonneg (h : EvenTest bs f) (hd : Gap bs d) (hr : 0 < R)
    {t : ℝ} (ht : t ∈ Set.Icc (1/2 : ℝ) 1) {z : ℂ}
    (hz : z ∈ closedBall (Complex.I * ((t*R : ℝ) : ℂ)) (d*R)) :
    0 ≤ Real.log ‖f z‖ + offset bs d * maxLog f ((1-2*d)*R) := by
  obtain ⟨hx, hy, hy'⟩ := tube_coords hd.pos hd.small hr ht hz
  let M := maxLog f ((1-2*d)*R)
  have hQ := mul_pos hd.inner_pos hr
  have hM : 0 ≤ M := maxLog_nonneg h.entire.1 h.normalized hQ
  by_cases hu : 0 ≤ Real.log ‖f z‖
  · exact add_nonneg hu (mul_nonneg (offset_nonneg bs d) hM)
  have hlow : -(bs.length : ℝ) * (((1-2*d)/d)^2 * M) ≤ verticalSum bs f z.re (R/4) :=
    sum_lower (cs := bs) (v := fun b => Real.log ‖f (point b z.re (R/4))‖)
      (fun _ hb => h.anchor_lower hd hr hx hb)
  have hmono := verticalSum_mono h.test h.admissible h.entire h.normalized z.re
    (show 0 < R/4 by positivity) hy
  have hbound : ∀ b ∈ bs, Real.log ‖f (point b z.re z.im)‖ ≤ M := by
    intro b hb
    by_cases h1 : b = 1
    · rw [h1, point_one]
      exact (le_of_not_ge hu).trans hM
    exact maxLog_bound h.entire.1 h.normalized hQ
      (small_scale_bound hd.pos hd.small hr (h.admissible.2 b hb) (hd.sep b hb h1) hx hy hy')
  have hhigh := sum_upper_at_one (v := fun b => Real.log ‖f (point b z.re z.im)‖)
    h.largest hM hbound
  rw [point_one] at hhigh
  have line := (hlow.trans hmono).trans hhigh
  change 0 ≤ Real.log ‖f z‖ + offset bs d * M
  unfold offset
  linarith only [line]

/-- A single Harnack constant works for all radii and all functions satisfying
the same fixed test. The value at the inner anchor is bounded by M. -/
theorem Gap.axis_control (hd : Gap bs d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ℂ → ℂ}, EvenTest bs f → ∀ {R : ℝ}, 0 < R →
      Real.log ‖f (Complex.I * R)‖ ≤ C * maxLog f ((1-2*d)*R) := by
  obtain ⟨H, hH, hseg⟩ := harmonic_harnack_segment (show (1/2 : ℝ) ≤ 1 by norm_num) hd.pos
  have hA := offset_nonneg bs d
  refine ⟨H * (1 + offset bs d), by positivity, ?_⟩
  intro f h R hr
  let M := maxLog f ((1-2*d)*R)
  let u := fun w => Real.log ‖f w‖ + offset bs d * M
  have hQ := mul_pos hd.inner_pos hr
  have hm : 0 ≤ M := maxLog_nonneg h.entire.1 h.normalized hQ
  have hh : ∀ t ∈ Set.Icc (1/2 : ℝ) 1,
      HarmonicOnNhd u (closedBall (Complex.I * ((t*R : ℝ) : ℂ)) (d*R)) := by
    intro t ht w hw
    have hi := (tube_coords hd.pos hd.small hr ht hw).2.1
    have hn := nonzero_upper h.test h.admissible h.entire h.normalized
      ((show 0 < R/4 by positivity).trans_le hi)
    exact ((h.entire.1.analyticAt w).harmonicAt_log_norm hn).add
      (harmonicAt_const (offset bs d * M))
  have line := hseg hr hh (fun _ ht _ hw => h.tube_nonneg hd hr ht hw)
  have ha : ‖Complex.I * (((1/2 : ℝ)*R : ℝ) : ℂ)‖ ≤ (1-2*d)*R := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith [hd.small]) hr.le
  have hbase : Real.log ‖f (Complex.I * (((1/2 : ℝ)*R : ℝ) : ℂ))‖ ≤ M :=
    maxLog_bound h.entire.1 h.normalized hQ ha
  calc
    _ ≤ u (Complex.I * R) := le_add_of_nonneg_right (mul_nonneg hA hm)
    _ ≤ _ := line
    _ ≤ H * (M + offset bs d * M) := mul_le_mul_of_nonneg_left
      (add_le_add_left hbase _) hH.le
    _ = H * (1 + offset bs d) * M := by ring

end
end NeonLean.Recurrence
