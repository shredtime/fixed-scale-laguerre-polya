module

public import Mathlib

@[expose] public section

/-! V5 §3. A Poisson-kernel comparison on a disk and a scale-independent
Harnack chain for the vertical segment in the recurrence. -/
namespace NeonLean

open Metric InnerProductSpace

/-- Upper Harnack estimate. Nonnegativity only on the boundary suffices. -/
theorem harmonic_harnack_disk {u : ℂ → ℝ} {c z : ℂ} {r : ℝ}
    (hu : HarmonicOnNhd u (closedBall c r))
    (hp : ∀ w ∈ sphere c r, 0 ≤ u w) (hz : ‖z - c‖ < r) :
    u z ≤ (r + ‖z - c‖) / (r - ‖z - c‖) * u c := by
  have hr := (norm_nonneg _).trans_lt hz
  have hzm : z ∈ ball c r := mem_ball_iff_norm.mpr hz
  have hzs : z ∉ sphere c |r| := by
    rw [abs_of_pos hr, mem_sphere_iff_norm]
    exact hz.ne
  have hu' : HarmonicOnNhd u (closedBall c |r|) := by simpa only [abs_of_pos hr] using hu
  have hi : CircleIntegrable u c r :=
    (hu'.continuousOn.mono sphere_subset_closedBall).circleIntegrable'
  have hk : ContinuousOn (Complex.re ∘ herglotzRieszKernel c z) (sphere c |r|) :=
    Complex.continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere hzs)
  let K := (r + ‖z - c‖) / (r - ‖z - c‖)
  calc
    u z = Real.circleAverage ((Complex.re ∘ herglotzRieszKernel c z) • u) c r :=
      (hu.circleAverage_re_herglotzRieszKernel_smul hzm).symm
    _ ≤ Real.circleAverage (K • u) c r := by
      apply Real.circleAverage_mono (hi.continuousOn_smul hk) hi.const_smul
      intro w hw
      rw [abs_of_pos hr] at hw
      change (herglotzRieszKernel c z w).re * u w ≤ K * u w
      rw [herglotzRieszKernel_def]
      exact mul_le_mul_of_nonneg_right (re_herglotzRieszKernel_le hw hzm) (hp w hw)
    _ = _ := by rw [Real.circleAverage_smul, hu'.circleAverage_eq]; rfl

/-- The half-radius constant works even when the function is identically zero. -/
theorem harmonic_harnack_half {u : ℂ → ℝ} {c z : ℂ} {r : ℝ} (hr : 0 < r)
    (hu : HarmonicOnNhd u (closedBall c r))
    (hp : ∀ w ∈ closedBall c r, 0 ≤ u w) (hz : ‖z - c‖ ≤ r / 2) :
    u z ≤ 3 * u c := by
  have hz' : ‖z - c‖ < r := by linarith
  refine (harmonic_harnack_disk hu (fun w hw => hp w (sphere_subset_closedBall hw)) hz').trans ?_
  apply mul_le_mul_of_nonneg_right _ (hp c (mem_closedBall_self hr.le))
  rw [div_le_iff₀ (sub_pos.mpr hz')]
  linarith

/-- If every center on the segment has a disk of relative radius δ, a
finite chain of half-radius steps controls the upper endpoint from the lower.
The number of steps is fixed before either the scale R or u is chosen. -/
theorem harmonic_harnack_segment {a δ : ℝ} (ha : a ≤ 1) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 0 < R → ∀ {u : ℂ → ℝ},
      (∀ t ∈ Set.Icc a 1, HarmonicOnNhd u
        (closedBall (Complex.I * ((t * R : ℝ) : ℂ)) (δ * R))) →
      (∀ t ∈ Set.Icc a 1, ∀ w ∈ closedBall (Complex.I * ((t * R : ℝ) : ℂ)) (δ * R),
        0 ≤ u w) →
      u (Complex.I * (R : ℂ)) ≤ C * u (Complex.I * ((a * R : ℝ) : ℂ)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((1 - a) / (δ / 2))
  rw [div_le_iff₀ (half_pos hδ)] at hN
  refine ⟨3 ^ N, by positivity, ?_⟩
  intro R hR u hu hp
  let p : ℝ → ℂ := fun t => Complex.I * ((t * R : ℝ) : ℂ)
  have chain (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc a 1) (hn : t - a ≤ n * (δ / 2)) :
      u (p t) ≤ 3 ^ n * u (p a) := by
    induction n generalizing t with
    | zero =>
      rw [Nat.cast_zero, zero_mul] at hn
      rw [le_antisymm (sub_nonpos.mp hn) ht.1, pow_zero, one_mul]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul] at hn
      let s := max a (t - δ / 2)
      have hst : s ≤ t := max_le ht.1 (sub_le_self t (half_pos hδ).le)
      have hs : s ∈ Set.Icc a 1 := ⟨le_max_left _ _, hst.trans ht.2⟩
      have hns : s - a ≤ n * (δ / 2) := by
        rw [sub_le_iff_le_add]
        exact max_le (le_add_of_nonneg_left (by positivity)) (by linarith)
      have hdist : ‖p t - p s‖ ≤ δ * R / 2 := by
        have hstep : t - s ≤ δ / 2 := by
          have hs' : t - δ / 2 ≤ s := le_max_right _ _
          linarith
        unfold p
        rw [← mul_sub, norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_sub,
          ← sub_mul, Complex.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hst) hR.le)]
        exact (mul_le_mul_of_nonneg_right hstep hR.le).trans_eq (by ring)
      calc
        u (p t) ≤ 3 * u (p s) := harmonic_harnack_half (mul_pos hδ hR) (hu s hs) (hp s hs) hdist
        _ ≤ 3 * (3 ^ n * u (p a)) := mul_le_mul_of_nonneg_left (ih s hs hns) (by norm_num)
        _ = 3 ^ (n + 1) * u (p a) := by rw [pow_succ', mul_assoc]
  simpa only [p, one_mul] using chain N 1 ⟨ha, le_rfl⟩ hN

end NeonLean
