module

public import NeonLean

@[expose] public section

/-! Bounds for the full holomorphic lift on the right half-plane. A tangent
disk centred on the positive real axis suffices near each point. -/
namespace NeonLean.L3
open Metric
noncomputable section

/-- The L1 dilation estimate and the L2 reverse comparison bound a fixed
multiple of the observation radius by the axis logarithm at that radius. -/
theorem uniform_max {bs : List ℝ} {f : ℂ → ℂ} (h : Recurrence.EvenTest bs f)
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 2 ≤ r → maxLog f (A * r) ≤ C * axisGrowth bs f r := by
  obtain ⟨_, _, hrec⟩ := h.recurrence
  obtain ⟨K, hK, hk⟩ := hrec.dilation (show 0 < 2 * A by positivity)
  refine ⟨K * growthFactor bs.length, mul_pos hK (growthFactor_pos _), ?_⟩
  intro r hr
  have hd := hk (r / 2) (by linarith)
  have hb := h.reverse_comparison (show 0 < r / 2 by linarith)
  rw [show 2 * A * (r / 2) = A * r by ring] at hd
  rw [show 2 * (r / 2) = r by ring] at hb
  rw [mul_assoc]
  exact hd.trans (mul_le_mul_of_nonneg_left hb hK.le)

/-- The half-plane is covered by disks tangent to its boundary at the origin. -/
private theorem tangent_disk {z : ℂ} (hz : 0 < z.re) :
    ∃ a : ℝ, 0 < a ∧ ‖z - (a : ℂ)‖ < a := by
  let a := (‖z‖ ^ 2 + 1) / (2 * z.re)
  have ha : 0 < a := by unfold a; positivity
  have he : a * (2 * z.re) = ‖z‖ ^ 2 + 1 := div_mul_cancel₀ _ (by positivity)
  refine ⟨a, ha, ?_⟩
  have hs : ‖z - (a : ℂ)‖ ^ 2 < a ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im]
    rw [Complex.sq_norm, Complex.normSq_apply] at he
    nlinarith only [he]
  exact lt_of_pow_lt_pow_left₀ 2 ha.le hs

/-- At the centre the lift is real, so a lower bound is needed as well.
Use the L1 area estimate on a disk of radius half the height. -/
private theorem axial_abs {bs : List ℝ} {f : ℂ → ℂ} (h : Recurrence.EvenTest bs f)
    {t : ℝ} (ht : 0 < t) :
    |Real.log ‖f (Complex.I * t)‖| ≤ 16 * maxLog f (2 * t) := by
  have hR : 0 < 2 * t := by positivity
  have hm := maxLog_nonneg h.entire.1 h.normalized hR
  have hn : ‖Complex.I * (t : ℂ)‖ = t := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_of_nonneg ht.le]
  have h0 : f ≠ 0 := by
    intro he
    have hh := h.normalized
    simp [he] at hh
  have hnz : ∀ w ∈ closedBall (Complex.I * t) (t / 2), f w ≠ 0 := by
    intro w hw hw0
    have hl := (Complex.abs_im_le_norm _).trans (mem_closedBall_iff_norm.mp hw)
    rw [Complex.sub_im, h.test.real_zeros h.admissible h.entire h0 hw0,
      Complex.I_mul_im, Complex.ofReal_re, zero_sub, abs_neg, abs_of_pos ht] at hl
    linarith
  have hl := disk_log_lower h.entire.1 h.normalized (half_pos ht) hR
    (by rw [hn]; linarith) hm
    (fun _ hw => maxLog_bound h.entire.1 h.normalized hR (mem_ball_zero_iff.mp hw).le) hnz
  rw [show 2 * t / (t / 2) = 4 by field_simp; ring] at hl
  have hu := maxLog_bound h.entire.1 h.normalized hR (z := Complex.I * t) (by rw [hn]; linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A quantitative Borel–Carathéodory estimate on a disk with a fixed
positive margin to the boundary. -/
private theorem interior_bound {F : ℂ → ℂ} {a ε M : ℝ}
    (ha : 0 < a) (he : 0 < ε) (hM : 0 < M)
    (hd : DifferentiableOn ℂ F (ball 0 a))
    (hr : ∀ w ∈ ball (0 : ℂ) a, (F w).re ≤ M) (hc : ‖F 0‖ ≤ 16 * M)
    {w : ℂ} (hw : ‖w‖ + ε ≤ a) : ‖F w‖ ≤ (34 * a / ε) * M := by
  have hw' : ‖w‖ < a := by linarith
  refine (Complex.borelCaratheodory hM hd (fun x hx => hr x hx) ha
    (mem_ball_zero_iff.mpr hw')).trans ?_
  rw [← add_div]
  calc
    _ ≤ (2 * M * a + 16 * M * (a + a)) / ε := by
      have hm : ε ≤ a - ‖w‖ := by linarith
      gcongr
    _ = _ := by ring

/-- The normalized complex logarithms are uniformly bounded in a neighbourhood
of every point of the right half-plane, with no order restriction. -/
theorem lift_bound {bs : List ℝ} {f G : ℂ → ℂ} (h : Recurrence.EvenTest bs f)
    (hne : f ≠ 1) (hd : DifferentiableOn ℂ G {w : ℂ | 0 < w.re})
    (hre : ∀ w : ℂ, 0 < w.re → (G w).re = Real.log ‖f (Complex.I * w)‖)
    (him : ∀ y : ℝ, 0 < y → (G y).im = 0) (z : ℂ) (hz : 0 < z.re) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ r : ℝ, 2 ≤ r →
      ∀ w ∈ ball z ε, ‖G (r * w)‖ ≤ C * axisGrowth bs f r := by
  obtain ⟨a, ha, hza⟩ := tangent_disk hz
  let ε := (a - ‖z - (a : ℂ)‖) / 2
  have he : 0 < ε := half_pos (sub_pos.mpr hza)
  obtain ⟨K, hK, hk⟩ := uniform_max h (show 0 < 2 * a by positivity)
  refine ⟨ε, 34 * a / ε * K, he, by positivity, ?_⟩
  intro r hr w hw
  have hrp : 0 < r := by linarith
  let T := fun v : ℂ => (r : ℂ) * (v + a)
  have ht : ∀ v ∈ ball (0 : ℂ) a, 0 < (T v).re := by
    intro v hv
    have hv' := (Complex.abs_re_le_norm v).trans_lt (mem_ball_zero_iff.mp hv)
    rw [abs_lt] at hv'
    unfold T
    rw [Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re]
    exact mul_pos hrp (by linarith)
  have hD : DifferentiableOn ℂ (G ∘ T) (ball 0 a) :=
    hd.comp (show DifferentiableOn ℂ T (ball 0 a) by unfold T; fun_prop)
      (fun v hv => ht v hv)
  have hR : 0 < 2 * a * r := by positivity
  have hM := maxLog_pos h.entire.1 h.normalized hne hR
  have hupper : ∀ v ∈ ball (0 : ℂ) a, ((G ∘ T) v).re ≤ maxLog f (2 * a * r) := by
    intro v hv
    rw [Function.comp_apply, hre _ (ht v hv)]
    apply maxLog_bound h.entire.1 h.normalized hR
    unfold T
    rw [norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_of_nonneg hrp.le,
      mul_comm (2 * a)]
    apply mul_le_mul_of_nonneg_left _ hrp.le
    refine (norm_add_le v (a : ℂ)).trans ?_
    rw [Complex.norm_of_nonneg ha.le]
    linarith [mem_ball_zero_iff.mp hv]
  have hcenter : ‖(G ∘ T) 0‖ ≤ 16 * maxLog f (2 * a * r) := by
    have ht' : 0 < r * a := mul_pos hrp ha
    have hc := Complex.re_add_im (G (r * a : ℝ))
    rw [him _ ht', Complex.ofReal_zero, zero_mul, add_zero] at hc
    rw [Function.comp_apply, show T 0 = ((r * a : ℝ) : ℂ) by simp [T],
      ← hc, Complex.norm_real, Real.norm_eq_abs,
      hre _ (by simpa using ht'), show 2 * a * r = 2 * (r * a) by ring]
    exact axial_abs h ht'
  have hw' : ‖w - (a : ℂ)‖ + ε ≤ a := by
    rw [mem_ball, dist_eq_norm] at hw
    have htri := norm_sub_le_norm_sub_add_norm_sub w z (a : ℂ)
    unfold ε at *
    linarith
  have hu := interior_bound ha he hM hD hupper hcenter hw'
  rw [Function.comp_apply, show T (w - a) = (r : ℂ) * w by simp [T]] at hu
  rw [mul_assoc (34 * a / ε)]
  exact hu.trans (mul_le_mul_of_nonneg_left (hk r hr) (by positivity))

end
end NeonLean.L3
