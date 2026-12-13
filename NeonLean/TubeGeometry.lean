module

public import NeonLean.HeightComparison

@[expose] public section

/-!
# Geometry of the vertical tube in the recurrence

The disks around the segment from iR/2 to iR have radius dR. The smaller
scales contract points in these disks into the inner disk of radius (1−2d)R.
For comparison at height R/4, the whole auxiliary disk stays above the axis.
-/

namespace NeonLean.Recurrence

theorem tube_coords {d R t : ℝ} (hd : 0 < d) (hd8 : d ≤ 1/8) (hr : 0 < R)
    (ht : t ∈ Set.Icc (1/2 : ℝ) 1) {z : ℂ}
    (hz : z ∈ Metric.closedBall (Complex.I * ((t * R : ℝ) : ℂ)) (d*R)) :
    |z.re| ≤ d*R ∧ R/4 ≤ z.im ∧ z.im ≤ (1+d)*R := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hx := (Complex.abs_re_le_norm _).trans hz
  have hy := (Complex.abs_im_le_norm _).trans hz
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero,
    zero_add] at hx hy
  obtain ⟨hl, hu⟩ := abs_le.mp hy
  refine ⟨hx, ?_, ?_⟩
  · have htr := mul_le_mul_of_nonneg_right ht.1 hr.le
    have hdr := mul_le_mul_of_nonneg_right hd8 hr.le
    linarith only [hl, htr, hdr, mul_pos hd hr]
  · linarith only [hu, mul_le_mul_of_nonneg_right ht.2 hr.le]

theorem small_scale_bound {d R b : ℝ} (hd : 0 < d) (hd8 : d ≤ 1/8) (hr : 0 < R)
    (hb : 0 < b) (hbg : b ≤ 1-4*d) {z : ℂ} (hx : |z.re| ≤ d*R)
    (hy : R/4 ≤ z.im) (hy' : z.im ≤ (1+d)*R) :
    ‖point b z.re z.im‖ ≤ (1-2*d)*R := by
  have hp : 0 ≤ z.im := le_trans (by positivity : 0 ≤ R/4) hy
  have hscale : 0 ≤ 1 - 4*d := by linarith only [hd8]
  refine (point_norm_le hb.le hp z.re).trans ?_
  have hprod := mul_le_mul hbg hy' hp hscale
  linarith only [hx, hprod, mul_pos hd (mul_pos hd hr)]

theorem anchor_geometry {d R b x : ℝ} (hd : 0 < d) (hd8 : d ≤ 1/8) (hr : 0 < R)
    (hb : 8*d ≤ b) (hb1 : b ≤ 1) (hx : |x| ≤ d*R) :
    ‖point b x (R/4)‖ + d*R ≤ (1-2*d)*R ∧
      ∀ w ∈ Metric.closedBall (point b x (R/4)) (d*R), 0 < w.im := by
  constructor
  · have hnorm := point_norm_le (by linarith : 0 ≤ b) (by positivity : 0 ≤ R/4) x
    have hdr := mul_le_mul_of_nonneg_right hd8 hr.le
    have hbr := mul_le_mul_of_nonneg_right hb1 hr.le
    linarith only [hnorm, hx, hdr, hbr, hr]
  · intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have him := (Complex.abs_im_le_norm _).trans hw
    rw [Complex.sub_im, point_im] at him
    have hbr := mul_le_mul_of_nonneg_right hb hr.le
    linarith only [(abs_le.mp him).1, hbr, mul_pos hd hr]

end NeonLean.Recurrence
