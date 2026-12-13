module

public import NeonLean.CircleMean

@[expose] public section

/-! Lists retain every multiplicity. The finite logarithm in the circular
integral represents the usual log away from the null set of zeros. -/
namespace NeonLean.Comparison
open Metric
noncomputable section

def scaleLog (bs : List ℝ) (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  (bs.map (fun b : ℝ => Real.log ‖f ((b : ℂ) * z)‖)).sum

def scaleSum (bs : List ℝ) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  (bs.map (fun b : ℝ => h ((b : ℂ) * z))).sum

theorem scaleLog_mean (bs : List ℝ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h0 : f 0 = 1) {s : ℝ} (hs : 0 < s) :
    CircleIntegrable (scaleLog bs f) 0 s ∧ 0 ≤ Real.circleAverage (scaleLog bs f) 0 s := by
  induction bs with
  | nil =>
    have he : scaleLog [] f = fun _ => 0 := by funext z; simp [scaleLog]
    rw [he, Real.circleAverage_const]
    exact ⟨circleIntegrable_const _ _ _, le_rfl⟩
  | cons b bs ih =>
    let g : ℂ → ℂ := fun z => f ((b : ℂ) * z)
    have hg : Differentiable ℂ g := hf.comp (differentiable_const _ |>.mul differentiable_id)
    have hg0 : g 0 = 1 := by simp [g, h0]
    have ha := Complex.analyticOnNhd_univ_iff_differentiable.mpr hg
    have hi : CircleIntegrable (fun z => Real.log ‖g z‖) 0 s :=
      (ha.mono (Set.subset_univ _)).meromorphicOn.circleIntegrable_log_norm
    have hm := circle_log_mean_le hg (z := 0) (by rw [hg0]; exact one_ne_zero) hs
    rw [hg0, norm_one, Real.log_one] at hm
    have he : scaleLog (b :: bs) f = fun z => Real.log ‖g z‖ + scaleLog bs f z := by
      funext z
      simp [scaleLog, g]
    rw [he, Real.circleAverage_fun_add hi ih.1]
    exact ⟨hi.add ih.1, add_nonneg hm ih.2⟩

/-- Remove just one top occurrence, leaving all other copies in the remainder. -/
theorem scaleLog_split {bs : List ℝ} (ht : 1 ∈ bs) (f : ℂ → ℂ) :
    ∃ cs : List ℝ, ∀ z, Real.log ‖f z‖ + scaleLog cs f z = scaleLog bs f z := by
  obtain ⟨l, r, rfl⟩ := List.append_of_mem ht
  refine ⟨l ++ r, ?_⟩
  intro z
  simp only [scaleLog, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
    Complex.ofReal_one, one_mul]
  ring

theorem scale_disk {s b : ℝ} (hp : 0 < b) (hle : b ≤ 1) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) s) : (b : ℂ) * z ∈ closedBall (0 : ℂ) s := by
  rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hp.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) hle).trans (mem_closedBall_zero_iff.mp hz)

variable {bs : List ℝ} {h f : ℂ → ℂ} {s : ℝ}

theorem scaleSum_analytic (hp : ∀ b ∈ bs, 0 < b) (hle : ∀ b ∈ bs, b ≤ 1)
    (hh : AnalyticOnNhd ℂ h (closedBall 0 s)) :
    AnalyticOnNhd ℂ (scaleSum bs h) (closedBall 0 s) := by
  induction bs with
  | nil =>
    have he : scaleSum [] h = fun _ => 0 := by funext z; simp [scaleSum]
    rw [he]
    exact analyticOnNhd_const
  | cons b bs ih =>
    intro z hz
    have hi := ih (fun c hc => hp c (List.mem_cons_of_mem _ hc))
      (fun c hc => hle c (List.mem_cons_of_mem _ hc)) z hz
    have hb := hh _ (scale_disk (hp b (by simp)) (hle b (by simp)) hz)
    have hn : AnalyticAt ℂ (fun w : ℂ => (b : ℂ) * w) z :=
      analyticAt_const.mul analyticAt_id
    have he : scaleSum (b :: bs) h = fun w => h ((b : ℂ) * w) + scaleSum bs h w := by
      funext w
      simp [scaleSum]
    rw [he]
    exact (hb.comp hn).add hi

theorem scaleSum_zero (bs : List ℝ) (h : ℂ → ℂ) :
    (scaleSum bs h 0).re = (bs.length : ℝ) * (h 0).re := by
  induction bs with
  | nil => simp [scaleSum]
  | cons b bs ih =>
    simp only [scaleSum, List.map_cons, List.sum_cons, mul_zero, Complex.add_re,
      List.length_cons, Nat.cast_add, Nat.cast_one] at *
    rw [ih]
    ring

theorem scaleSum_sub_zero (bs : List ℝ) (h : ℂ → ℂ) (z : ℂ) :
    (bs.map (fun b : ℝ => h ((b : ℂ) * z) - h 0)).sum = scaleSum bs h z - scaleSum bs h 0 := by
  induction bs with
  | nil => simp [scaleSum]
  | cons b bs ih =>
    simp only [scaleSum, List.map_cons, List.sum_cons, mul_zero] at *
    rw [ih]
    ring

theorem scaleLog_le_scaleSum (hp : ∀ b ∈ bs, 0 < b) (hle : ∀ b ∈ bs, b ≤ 1)
    (hmajor : ∀ w ∈ closedBall (0 : ℂ) s, f w ≠ 0 → Real.log ‖f w‖ ≤ (h w).re)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) s) (hn : ∀ b ∈ bs, f ((b : ℂ) * z) ≠ 0) :
    scaleLog bs f z ≤ (scaleSum bs h z).re := by
  induction bs with
  | nil => simp [scaleLog, scaleSum]
  | cons b bs ih =>
    have hi := ih (fun c hc => hp c (List.mem_cons_of_mem _ hc))
      (fun c hc => hle c (List.mem_cons_of_mem _ hc)) (fun c hc => hn c (List.mem_cons_of_mem _ hc))
    have hb := hmajor _ (scale_disk (hp b (by simp)) (hle b (by simp)) hz) (hn b (by simp))
    simp only [scaleLog, scaleSum, List.map_cons, List.sum_cons, Complex.add_re]
    exact add_le_add hb hi

end
end NeonLean.Comparison
