module

public import NeonLean.L3.Montel
public import NeonLean.L3.Weights
public import NeonLean.L3.Window

@[expose] public section

/-! Two uses of the same compactness principle. We take a common limit
at every point of the open half-plane. All bounds persist with their
original constants, including across the second passage to a limit. -/
namespace NeonLean.L3
open Filter Metric
open scoped Topology
noncomputable section

def right : Set ℂ := {z | 0 < z.re}

theorem right_open : IsOpen right :=
  isOpen_lt continuous_const Complex.continuous_re

def tail : Filter ℕ := (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)

instance : NeBot tail := by unfold tail; infer_instance

theorem tail_le : tail ≤ atTop := Ultrafilter.of_le _

/-- No countability requirement on the set of points. -/
theorem extract {F : ℕ → ℂ → ℂ}
    (hb : ∀ z ∈ right, ∃ C : ℝ, ∀ n, ‖F n z‖ ≤ C) :
    ∃ G : ℂ → ℂ, ∀ z ∈ right, Tendsto (fun n => F n z) tail (𝓝 (G z)) := by
  have hx (z : ℂ) : ∃ w : ℂ, z ∈ right → Tendsto (fun n => F n z) tail (𝓝 w) := by
    by_cases hz : z ∈ right
    · obtain ⟨C, hC⟩ := hb z hz
      let u := Ultrafilter.map (fun n => F n z) (Ultrafilter.of (atTop : Filter ℕ))
      have hm : closedBall (0 : ℂ) C ∈ u := by
        change ∀ᶠ n in tail, F n z ∈ closedBall (0 : ℂ) C
        exact Eventually.of_forall fun n => mem_closedBall_zero_iff.mpr (hC n)
      obtain ⟨x, _, ht⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' u hm
      exact ⟨x, fun _ => ht⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose G hG using hx
  exact ⟨G, hG⟩

theorem eigen_limit {X : ℕ → ℝ} {F : ℕ → ℂ → ℂ} {q d : ℝ}
    (hx : CriticalGrowth X q) (hd : 0 < d)
    (he : ∀ z : ℂ, ∀ k, F k (d * z) = F (k + 1) z)
    (hb : ∀ z ∈ right, ∃ C : ℝ, ∀ k, ‖F k z‖ ≤ C * X k) :
    ∃ (W : ℕ → ℂ → ℂ) (G : ℂ → ℂ), (∀ n, Blend F X (W n) 1) ∧
      (∀ z ∈ right, Tendsto (fun n => W n z) tail (𝓝 (G z))) ∧
      ∀ z ∈ right, G (d * z) = (q : ℂ) * G z := by
  obtain ⟨p, N, hp, hpq, hs, hsInf, ht⟩ := hx.windows
  let S (i : ℕ) := ∑ k ∈ Finset.range (N i), X k / p i ^ k
  let W (i : ℕ) := window F (p i) (N i) (S i)
  have hw (i) : Blend F X (W i) 1 := window_blend (hp i) _ (hs i) rfl
  have hb' (z) (hz : z ∈ right) : ∃ C : ℝ, ∀ n, ‖W n z‖ ≤ C := by
    obtain ⟨C, hc⟩ := hb z hz
    exact ⟨C, fun i => by simpa only [mul_one] using (hw i).norm_le hc⟩
  obtain ⟨G, hg⟩ := extract hb'
  refine ⟨W, G, hw, hg, ?_⟩
  intro z hz
  have hz' : (d : ℂ) * z ∈ right := by
    change 0 < ((d : ℂ) * z).re
    rw [Complex.re_ofReal_mul]
    exact mul_pos hd hz
  obtain ⟨C, hc⟩ := hb z hz
  have hzero := (endpoint_vanish hp hpq hs hsInf ht hc (he z)).mono_left tail_le
  have hp' : Tendsto (fun i => (p i : ℂ)) tail (𝓝 (q : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (hpq.mono_left tail_le)
  exact sub_eq_zero.mp (tendsto_nhds_unique ((hg _ hz').sub (hp'.mul (hg z hz))) hzero)

end
end NeonLean.L3
