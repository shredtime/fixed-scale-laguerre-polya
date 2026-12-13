module

public import NeonLean.L3.Tests

@[expose] public section

/-! The off-axis tests are linear inequalities in the real part of the lift.
They persist under positive combinations and pointwise limits. -/
namespace NeonLean.L3
open Filter
open scoped Topology ComplexConjugate

theorem Inequalities.zero (bs : List ℝ) : Inequalities bs 0 0 := by
  constructor <;> intros <;> simp

theorem Inequalities.add {bs : List ℝ} {F G : ℂ → ℂ} {m n : ℝ}
    (hf : Inequalities bs F m) (hg : Inequalities bs G n) :
    Inequalities bs (F + G) (m + n) := by
  constructor
  · simp only [Pi.add_apply, Complex.add_re, List.sum_map_add, mul_add, hf.mass, hg.mass]
  · intro x y t hy ht
    simp only [Pi.add_apply, Complex.add_re, List.sum_map_add]
    exact add_le_add (hf.vertical x y t hy ht) (hg.vertical x y t hy ht)
  · intro x w hw
    have e := add_le_add (hf.circle x w hw) (hg.circle x w hw)
    simp only [Pi.add_apply, Complex.add_re, List.sum_map_add, mul_add] at e ⊢
    rw [add_add_add_comm]
    exact e

theorem Inequalities.smul {bs : List ℝ} {F : ℂ → ℂ} {m c : ℝ}
    (hf : Inequalities bs F m) (hc : 0 ≤ c) :
    Inequalities bs (c • F) (c * m) := by
  constructor
  · simp only [Pi.smul_apply, Complex.real_smul, Complex.re_ofReal_mul, List.sum_map_mul_left]
    rw [mul_left_comm, hf.mass]
  · intro x y t hy ht
    simp only [Pi.smul_apply, Complex.real_smul, Complex.re_ofReal_mul, List.sum_map_mul_left]
    exact mul_le_mul_of_nonneg_left (hf.vertical x y t hy ht) hc
  · intro x w hw
    simp only [Pi.smul_apply, Complex.real_smul, Complex.re_ofReal_mul, ← mul_add,
      List.sum_map_mul_left]
    rw [mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (hf.circle x w hw) hc

private theorem sum_tendsto {ι : Type*} {l : Filter ι} {bs : List ℝ}
    {F : ι → ℝ → ℝ} {G : ℝ → ℝ}
    (ht : ∀ b ∈ bs, Tendsto (fun i => F i b) l (𝓝 (G b))) :
    Tendsto (fun i => (bs.map (F i)).sum) l (𝓝 (bs.map G).sum) := by
  induction bs with
  | nil => simpa only [List.map_nil, List.sum_nil] using
      (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℝ)) l (𝓝 0))
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (ht b (by simp)).add (ih fun c hc => ht c (List.mem_cons_of_mem _ hc))

/-- No convergence on the boundary is presumed. All evaluation points lie
in the open right half-plane because every prescribed scale is positive. -/
theorem Inequalities.limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {bs : List ℝ} {F : ι → ℂ → ℂ} {G : ℂ → ℂ}
    (hb : Admissible bs) (hF : ∀ i, Inequalities bs (F i) 1)
    (ht : ∀ w : ℂ, 0 < w.re → Tendsto (fun i => F i w) l (𝓝 (G w))) :
    Inequalities bs G 1 := by
  have hsum (x : ℝ) (w : ℂ) (hw : 0 < w.re) :
      Tendsto (fun i => (bs.map (fun b : ℝ => (F i (↑b * w - Complex.I * ↑x)).re)).sum) l
        (𝓝 (bs.map (fun b : ℝ => (G (↑b * w - Complex.I * ↑x)).re)).sum) := by
    apply sum_tendsto
    intro b h
    exact Complex.continuous_re.continuousAt.tendsto.comp
      (ht (↑b * w - Complex.I * ↑x) (by simpa using mul_pos (hb.2 b h) hw))
  constructor
  · have e := (hsum 0 1 (by simp)).const_mul (2 : ℝ)
    simp only [mul_one, Complex.ofReal_zero, mul_zero, sub_zero] at e
    have hc : Tendsto (fun _ : ι => (1 : ℝ)) l (𝓝 1) := tendsto_const_nhds
    exact tendsto_nhds_unique e (hc.congr (fun i => (hF i).mass.symm))
  · intro x y t hy ht'
    exact le_of_tendsto_of_tendsto (hsum x y hy) (hsum x t (hy.trans_le ht'))
      (Eventually.of_forall fun i => (hF i).vertical x y t hy ht')
  · intro x w hw
    rw [List.sum_map_add]
    apply le_of_tendsto_of_tendsto ((hsum x w hw).add (hsum x (star w) hw))
      ((hsum x ‖w‖ (hw.trans_le (Complex.re_le_norm _))).const_mul (2 : ℝ))
    exact Eventually.of_forall fun i => by
      simpa only [List.sum_map_add] using (hF i).circle x w hw

end NeonLean.L3
