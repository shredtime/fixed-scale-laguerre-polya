module

public import Mathlib

@[expose] public section

/-! A bound for the harmonic part of the mixed product on a good circle. -/
namespace NeonLean.Comparison
open Metric InnerProductSpace

/-- The boundary values of the main harmonic majorant contribute one copy
to V, leaving W with nonnegative mean. The inequality Re G ≥ V bounds the
negative part of Re G by the nonnegative deficit E - V. -/
theorem mean_control {s E L : ℝ} (hs : 0 < s) {V W : ℂ → ℝ}
    (hv : CircleIntegrable V 0 s) (hw : CircleIntegrable W 0 s)
    (hv0 : 0 ≤ Real.circleAverage V 0 s) (hw0 : 0 ≤ Real.circleAverage W 0 s)
    (hub : ∀ z ∈ sphere (0 : ℂ) s, V z ≤ E) {G h : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G (closedBall 0 s)) (hh : AnalyticOnNhd ℂ h (closedBall 0 s))
    (hgt : ∀ z ∈ sphere (0 : ℂ) s, V z ≤ (G z).re)
    (hrest : ∀ z ∈ sphere (0 : ℂ) s, (h z).re + W z = V z)
    (hg0 : (G 0).re = L * (h 0).re) (hL : 0 ≤ L) :
    (h 0).re ≤ E ∧ Real.circleAverage (fun w => |(G w).re|) 0 s ≤ (L+2)*E := by
  have hhr : HarmonicOnNhd (fun z => (h z).re) (closedBall 0 |s|) := by
    rw [abs_of_pos hs]
    exact fun z hz => (hh z hz).harmonicAt_re
  have hGr : HarmonicOnNhd (fun z => (G z).re) (closedBall 0 |s|) := by
    rw [abs_of_pos hs]
    exact fun z hz => (hG z hz).harmonicAt_re
  have hi : CircleIntegrable (fun z => (h z).re) 0 s :=
    (hhr.continuousOn.mono sphere_subset_closedBall).circleIntegrable'
  have gi : CircleIntegrable (fun z => (G z).re) 0 s :=
    (hGr.continuousOn.mono sphere_subset_closedBall).circleIntegrable'
  have hvE : Real.circleAverage V 0 s ≤ E :=
    Real.circleAverage_mono_on_of_le_circle hv (by rwa [abs_of_pos hs])
  have hE : 0 ≤ E := hv0.trans hvE
  have h0 : (h 0).re ≤ E := by
    have he : Real.circleAverage ((fun z => (h z).re) + W) 0 s = Real.circleAverage V 0 s := by
      apply Real.circleAverage_congr_sphere
      rw [abs_of_pos hs]
      exact fun z hz => hrest z hz
    rw [Real.circleAverage_add hi hw, hhr.circleAverage_eq] at he
    linarith only [he, hw0, hvE]
  refine ⟨h0, ?_⟩
  have hc := circleIntegrable_const E (0 : ℂ) s
  have hdef := (hc.sub hv).const_smul (a := (2 : ℝ))
  have hbound := Real.circleAverage_mono gi.abs (gi.add hdef) (by
    rw [abs_of_pos hs]
    intro z hz
    change |(G z).re| ≤ (G z).re + (2 : ℝ) * (E - V z)
    exact abs_le.mpr ⟨by linarith only [hgt z hz, hE], by linarith only [hub z hz]⟩)
  rw [Real.circleAverage_add gi hdef, hGr.circleAverage_eq, Real.circleAverage_smul,
    Real.circleAverage_sub hc hv, Real.circleAverage_const, smul_eq_mul, hg0] at hbound
  exact hbound.trans (by linarith only [hv0, mul_le_mul_of_nonneg_left h0 hL])

end NeonLean.Comparison
