module

public import NeonLean

@[expose] public section

/-! A single analytic lift for all positive dilations. The Cayley involution
reduces the half-plane to the open disk, where harmonic conjugates exist.
Reflection then fixes the imaginary constant on the positive real axis. -/
namespace NeonLean.L3

open Metric InnerProductSpace
open scoped ComplexConjugate
noncomputable section

private def turn (z : ℂ) : ℂ := (1 - z) / (1 + z)

private theorem turn_analytic {z : ℂ} (hz : 1 + z ≠ 0) : AnalyticAt ℂ turn z :=
  (analyticAt_const.sub analyticAt_id).div (analyticAt_const.add analyticAt_id) hz

private theorem half_denom {z : ℂ} (hz : 0 < z.re) : 1 + z ≠ 0 := by
  intro he
  have h := congrArg Complex.re he
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at h
  linarith

private theorem disk_denom {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 + z ≠ 0 := by
  intro he
  have h := mem_ball_zero_iff.mp hz
  rw [show z = -1 from eq_neg_of_add_eq_zero_left ((add_comm z 1).trans he)] at h
  simp at h

private theorem turn_disk {z : ℂ} (hz : 0 < z.re) : turn z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, turn, norm_div, div_lt_one (norm_pos_iff.mpr (half_denom hz))]
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.sub_re, Complex.sub_im]
  linarith

private theorem turn_half {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < (turn z).re := by
  have h := mem_ball_zero_iff.mp hz
  have hs : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  rw [turn, Complex.div_re, ← add_div]
  apply div_pos _ (Complex.normSq_pos.mpr (disk_denom hz))
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.sub_re, Complex.sub_im, Complex.normSq_apply] at *
  linarith

private theorem turn_twice {z : ℂ} (hz : 0 < z.re) : turn (turn z) = z := by
  rw [turn, div_eq_iff (disk_denom (turn_disk hz)), turn]
  have hn := half_denom hz
  field_simp
  ring

/-- The lift is holomorphic on the right half-plane and real on its real ray.
Its real part is the logarithmic modulus after rotating into the upper half-plane. -/
theorem exists_lift {bs : List ℝ} {f : ℂ → ℂ} (h : Recurrence.EvenTest bs f) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {w : ℂ | 0 < w.re} ∧
      (∀ w : ℂ, 0 < w.re → (G w).re = Real.log ‖f (Complex.I * w)‖) ∧
      ∀ y : ℝ, 0 < y → (G y).im = 0 := by
  let F : ℂ → ℂ := fun z => f (Complex.I * turn z)
  have hh : HarmonicOnNhd (fun z => Real.log ‖F z‖) (ball (0 : ℂ) 1) := by
    intro z hz
    have ha : AnalyticAt ℂ F z :=
      (h.entire.1.analyticAt _).comp (analyticAt_const.mul (turn_analytic (disk_denom hz)))
    apply ha.harmonicAt_log_norm
    apply Recurrence.nonzero_upper h.test h.admissible h.entire h.normalized
    simpa using turn_half hz
  obtain ⟨g, hg, hre⟩ := hh.exists_analyticOnNhd_ball_re_eq
  let H := g ∘ turn
  have hd : ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ H w := by
    intro w hw
    exact ((hg _ (turn_disk hw)).comp (turn_analytic (half_denom hw))).differentiableAt
  have hv : ∀ w : ℂ, 0 < w.re → (H w).re = Real.log ‖f (Complex.I * w)‖ := by
    intro w hw
    have he : (g (turn w)).re = Real.log ‖F (turn w)‖ := hre (turn_disk hw)
    simpa only [H, Function.comp_apply, F, turn_twice hw] using he
  refine ⟨fun w => (H w + conj (H (conj w))) / 2, ?_, ?_, ?_⟩
  · intro w hw
    have hc : DifferentiableAt ℂ (conj ∘ H ∘ conj) w :=
      differentiableAt_conj_conj_iff.mpr (hd (conj w) hw)
    exact ((hd w hw).add hc |>.div_const 2).differentiableWithinAt
  · intro w hw
    have he : ‖f (Complex.I * conj w)‖ = ‖f (Complex.I * w)‖ := by
      rw [← Complex.norm_conj (f (Complex.I * w)), h.entire.conj_apply,
        map_mul, Complex.conj_I, neg_mul, h.even]
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.conj_re, hv w hw,
      hv (conj w) hw, he]
    ring
  · intro y _
    simp

end
end NeonLean.L3
