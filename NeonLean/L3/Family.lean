module

public import NeonLean.L3.Compact
public import NeonLean.L3.TestLimits
public import NeonLean.L3.Grid
public import NeonLean.L3.Bound
public import NeonLean.L3.Lift

@[expose] public section

/-! Transport the finite-scale hypotheses along geometric orbits and through
positive finite averages. Bounds in the family are uniform in the mesh. -/
namespace NeonLean.L3
open Filter Metric
open scoped Topology
noncomputable section

structure Family (bs : List ℝ) (Φ : ℝ → ℝ) (G : ℂ → ℂ) (F : ℂ → ℂ) (m : ℝ) : Prop where
  holo : DifferentiableOn ℂ F right
  real_one : (F 1).im = 0
  tests : Inequalities bs F m
  bound : ∀ z ∈ right, ∀ C : ℝ, (∀ r : ℝ, 2 ≤ r → ‖G (r * z)‖ ≤ C * Φ r) →
    ‖F z‖ ≤ C * m

def Controlled (Φ : ℝ → ℝ) (G : ℂ → ℂ) : Prop :=
  ∀ z ∈ right, ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ r : ℝ, 2 ≤ r →
    ∀ w ∈ ball z ε, ‖G (r * w)‖ ≤ C * Φ r

variable {bs : List ℝ} {Φ : ℝ → ℝ} {G : ℂ → ℂ}

theorem Family.blend {X : ℕ → ℝ} {F : ℕ → ℂ → ℂ}
    (hf : ∀ i, Family bs Φ G (F i) (X i)) {f : ℂ → ℂ} {m : ℝ}
    (hb : Blend F X f m) : Family bs Φ G f m := by
  refine ⟨?_, ?_, ?_, fun z hz C hc => hb.norm_le (fun k => (hf k).bound z hz C hc)⟩
  · induction hb with
    | term i => exact (hf i).holo
    | zero => exact differentiableOn_const _
    | add _ _ hi hj => exact hi.add hj
    | scale _ _ hi => exact hi.const_smul _
  · induction hb with
    | term i => exact (hf i).real_one
    | zero => simp
    | add _ _ hi hj => simp [hi, hj]
    | scale _ _ hi => simp [Complex.real_smul, hi]
  · induction hb with
    | term i => exact (hf i).tests
    | zero => exact Inequalities.zero _
    | add _ _ hi hj => exact hi.add hj
    | scale hc _ hi => exact hi.smul hc

theorem Family.normal {F : ℕ → ℂ → ℂ}
    (h : Controlled Φ G) (hf : ∀ n, Family bs Φ G (F n) 1) :
    ∀ z ∈ right, ∃ ε C : ℝ, 0 < ε ∧ ∀ n, ∀ w ∈ ball z ε, ‖F n w‖ ≤ C := by
  intro z hz
  obtain ⟨ε, C, hp, _, hc⟩ := h z hz
  obtain ⟨δ, hd, hs⟩ := Metric.isOpen_iff.mp right_open z hz
  refine ⟨min ε δ, C, lt_min hp hd, ?_⟩
  intro n w hw
  obtain ⟨he, hw'⟩ := lt_min_iff.mp (mem_ball.mp hw)
  simpa only [mul_one] using (hf n).bound w (hs (mem_ball.mpr hw')) C
    (fun r hr => hc r hr w (mem_ball.mpr he))

theorem Family.limit {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (hb : Admissible bs)
    (h : Controlled Φ G) (hf : ∀ n, Family bs Φ G (F n) 1)
    (ht : ∀ w ∈ right, Tendsto (fun n => F n w) tail (𝓝 (g w))) :
    Family bs Φ G g 1 := by
  refine ⟨diff_of_pointwise right_open (fun i => (hf i).holo) (normal h hf) ht, ?_,
    Inequalities.limit hb (fun i => (hf i).tests) ht, ?_⟩
  · have hone : (1 : ℂ) ∈ right := by simp [right]
    exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp (ht 1 hone))
      (tendsto_const_nhds.congr (fun n => (hf n).real_one.symm))
  · intro z hz C hc
    exact le_of_tendsto (ht z hz).norm
      (Eventually.of_forall fun n => (hf n).bound z hz C hc)

theorem orbit_family {f : ℂ → ℂ} (h : Recurrence.EvenTest bs f)
    (hd : DifferentiableOn ℂ G right)
    (hre : ∀ w : ℂ, 0 < w.re → (G w).re = Real.log ‖f (Complex.I * w)‖)
    (him : ∀ y : ℝ, 0 < y → (G y).im = 0)
    (r : ℝ) (hr : 2 ≤ r) :
    Family bs (axisGrowth bs f) G (fun w => G (r * w)) (axisGrowth bs f r) := by
  have hp : 0 < r := by linarith
  refine ⟨?_, by simpa using him r hp, lift_tests h hre r hp, fun _ _ _ hc => hc r hr⟩
  refine hd.comp (show DifferentiableOn ℂ (fun w : ℂ => (r : ℂ) * w) right by fun_prop) ?_
  intro w hw
  change 0 < ((r : ℂ) * w).re
  rw [Complex.re_ofReal_mul]
  exact mul_pos hp hw

/-- A single mesh produces a genuine eigenfunction at the exact upper order. -/
theorem mesh {ρ d : ℝ} (hb : Admissible bs)
    (hpos : ∀ r, 0 < r → 0 < Φ r) (hmono : MonotoneOn Φ (Set.Ici 0))
    (ho : Comparison.logOrder Φ = (ρ : EReal)) (hd : 1 < d)
    (hc : Controlled Φ G)
    (horbit : ∀ r : ℝ, 2 ≤ r → Family bs Φ G (fun w => G (r * w)) (Φ r)) :
    ∃ g : ℂ → ℂ, Family bs Φ G g 1 ∧
      ∀ w ∈ right, g (d * w) = (↑(d ^ ρ) : ℂ) * g w := by
  let r (k : ℕ) := 2 * d ^ k
  let F (k : ℕ) (w : ℂ) := G (r k * w)
  have hr (k) : 2 ≤ r k := le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hd.le)
  have he (z : ℂ) (k : ℕ) : F k (d * z) = F (k + 1) z := by
    simp only [F, r, pow_succ, Complex.ofReal_mul]
    ring_nf
  have hu (z) (hz : z ∈ right) : ∃ C : ℝ, ∀ k, ‖F k z‖ ≤ C * Φ (r k) := by
    obtain ⟨ε, C, hp, _, hC⟩ := hc z hz
    exact ⟨C, fun k => hC _ (hr k) _ (mem_ball_self hp)⟩
  obtain ⟨W, g, hw, ht, heig⟩ := eigen_limit (grid_growth hpos hmono ho hd)
    (zero_lt_one.trans hd) he hu
  exact ⟨g, Family.limit hb hc (fun i => Family.blend (fun k => horbit _ (hr k)) (hw i)) ht, heig⟩

end
end NeonLean.L3
