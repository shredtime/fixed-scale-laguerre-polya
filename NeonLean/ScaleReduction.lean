module

public import NeonLean.Necessity

@[expose] public section

/-! Scale normalization and a reduction of the full target to mixed scales.
The second argument is an auxiliary reduction, distinct from V5 §2.1.
Only one list is given. Its rescaling and product follow from that one test. -/
namespace NeonLean

theorem TestNonneg.scale {bs : List ℝ} {r : ℕ} {f : ℂ → ℂ} (ht : TestNonneg bs r f)
    (df : Differentiable ℂ f) {c : ℝ} (hc : 0 ≤ c) :
    TestNonneg (bs.map (· * c)) r f := by
  rw [testNonneg_iff_jet] at ht ⊢
  intro x
  rw [shiftedProduct_scale]
  exact (ht x).scale (shiftedProduct_differentiable bs r df x) hc

theorem TestNonneg.append {bs cs : List ℝ} {r s : ℕ} {f : ℂ → ℂ}
    (ht : TestNonneg bs r f) (hu : TestNonneg cs s f) (df : Differentiable ℂ f) :
    TestNonneg (bs ++ cs) (r + s) f := by
  rw [testNonneg_iff_jet] at ht hu ⊢
  intro x
  rw [shiftedProduct_append]
  exact (ht x).mul (hu x) (shiftedProduct_differentiable bs r df x)
    (shiftedProduct_differentiable cs s df x)

theorem Admissible.scale {bs : List ℝ} (hb : Admissible bs) {c : ℝ} (hc : 0 < c) :
    Admissible (bs.map (· * c)) := by
  refine ⟨by simpa using hb.1, ?_⟩
  intro x hx
  obtain ⟨b, hmem, rfl⟩ := List.mem_map.mp hx
  exact mul_pos (hb.2 _ hmem) hc

theorem HasTwoScales.scale {bs : List ℝ} (ht : HasTwoScales bs) {c : ℝ} (hc : 0 < c) :
    HasTwoScales (bs.map (· * c)) := by
  obtain ⟨b, d, hb, hd, hne⟩ := ht
  exact ⟨b*c, d*c, List.mem_map.mpr ⟨b, hb, rfl⟩, List.mem_map.mpr ⟨d, hd, rfl⟩,
    fun e => hne (mul_right_cancel₀ hc.ne' e)⟩

theorem Admissible.normalize_scales {bs : List ℝ} (hb : Admissible bs) :
    ∃ c : ℝ, 0 < c ∧ 1 ∈ bs.map (· * c) ∧ ∀ b ∈ bs.map (· * c), b ≤ 1 := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil bs hb.1
  have hs : bs.toFinset.Nonempty := ⟨a, List.mem_toFinset.mpr ha⟩
  let m := bs.toFinset.max' hs
  have hm : m ∈ bs := List.mem_toFinset.mp (Finset.max'_mem _ hs)
  have hp := hb.2 m hm
  refine ⟨m⁻¹, inv_pos.mpr hp, List.mem_map.mpr ⟨m, hm, mul_inv_cancel₀ hp.ne'⟩, ?_⟩
  intro b h
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
  rw [← div_eq_mul_inv]
  exact (div_le_one hp).mpr (Finset.le_max' _ _ (List.mem_toFinset.mpr hd))

/-- Doubling the scales and appending does not ask for any additional test on f. -/
theorem TestNonneg.to_mixed {bs : List ℝ} {r : ℕ} {f : ℂ → ℂ}
    (ht : TestNonneg bs r f) (hb : Admissible bs) (df : Differentiable ℂ f) :
    ∃ cs, Admissible cs ∧ HasTwoScales cs ∧ TestNonneg cs (r + r) f := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil bs hb.1
  have hp := hb.2 a ha
  have h₂ : (0 : ℝ) < 2 := by norm_num
  refine ⟨bs ++ bs.map (· * 2), ⟨?_, ?_⟩, ?_, ht.append (ht.scale df h₂.le) df⟩
  · simp [hb.1]
  · intro b h
    exact (List.mem_append.mp h).elim (hb.2 b) ((hb.scale h₂).2 b)
  · exact ⟨a, a * 2, List.mem_append_left _ ha,
      List.mem_append_right _ (List.mem_map.mpr ⟨a, ha, rfl⟩), by linarith⟩

/-- This proves an equivalence of targets. The mixed-scale target remains open. -/
theorem fixedScaleStatement_iff_mixed : FixedScaleStatement ↔ MixedScaleForward := by
  constructor
  · intro h bs r f hb _ hf
    exact (h bs r f hb hf).mpr
  · intro h bs r f hb hf
    refine ⟨fun hl => hl.testNonneg bs r, ?_⟩
    intro ht
    obtain ⟨cs, hc, htwo, htest⟩ := ht.to_mixed hb hf.1
    exact h cs (r + r) f hc htwo hf htest

end NeonLean
