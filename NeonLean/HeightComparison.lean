module

public import NeonLean.Vertical

@[expose] public section

/-! Compare at two strictly positive heights. The sum counts occurrences of a
scale, and no individual term is asserted to be monotone. -/
namespace NeonLean
namespace Recurrence
noncomputable section

def point (b x y : ℝ) : ℂ := x + Complex.I * b * y

def verticalSum (bs : List ℝ) (f : ℂ → ℂ) (x y : ℝ) : ℝ :=
  (bs.map (fun b => Real.log ‖f (point b x y)‖)).sum

@[simp] theorem point_im (b x y : ℝ) : (point b x y).im = b * y := by simp [point]

@[simp] theorem point_one (z : ℂ) : point 1 z.re z.im = z := by
  rw [point, Complex.ofReal_one, mul_one, mul_comm Complex.I, Complex.re_add_im]

theorem point_norm_le {b y : ℝ} (hb : 0 ≤ b) (hy : 0 ≤ y) (x : ℝ) :
    ‖point b x y‖ ≤ |x| + b * y := by
  unfold point
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_of_nonneg hb, Complex.norm_of_nonneg hy, one_mul]

theorem nonzero_upper {bs : List ℝ} {f : ℂ → ℂ} (ht : TestNonneg bs 0 f)
    (hb : Admissible bs) (hf : IsRealEntire f) (h0 : f 0 = 1) {z : ℂ} (hz : 0 < z.im) :
    f z ≠ 0 := by
  have hn : f ≠ 0 := by intro e; simp [e] at h0
  exact fun h => hz.ne' (ht.real_zeros hb hf hn h)

/-- The extension to EReal is only removed at nonvanishing points. -/
theorem verticalSum_log {bs : List ℝ} {f : ℂ → ℂ} (ht : TestNonneg bs 0 f)
    (hb : Admissible bs) (hf : IsRealEntire f) (h0 : f 0 = 1) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    logModulus (shiftedProduct bs 0 f x) y = ((2 * verticalSum bs f x y : ℝ) : EReal) := by
  have e (cs : List ℝ) (hc : ∀ b ∈ cs, 0 < b) :
      (cs.map (fun b => logModulus f (point b x y))).sum =
        (verticalSum cs f x y : EReal) := by
    unfold verticalSum
    induction cs with
    | nil => simp
    | cons b cs ih =>
      have pos : 0 < (point b x y).im := by
        rw [point_im]
        exact mul_pos (hc b (by simp)) hy
      simp only [List.map_cons, List.sum_cons, EReal.coe_add,
        logModulus_of_ne_zero (nonzero_upper ht hb hf h0 pos)]
      rw [ih fun c h => hc c (List.mem_cons_of_mem _ h)]
  rw [logModulus_shiftedProduct_real bs hf, EReal.coe_mul]
  have two : ((2 : ℝ) : EReal) = 2 := by
    rw [← one_add_one_eq_two, EReal.coe_add, EReal.coe_one, one_add_one_eq_two]
  rw [two]
  exact congrArg (fun v : EReal => 2 * v) (e bs hb.2)

theorem verticalSum_mono {bs : List ℝ} {f : ℂ → ℂ} (ht : TestNonneg bs 0 f)
    (hb : Admissible bs) (hf : IsRealEntire f) (h0 : f 0 = 1) (x : ℝ)
    {v y : ℝ} (hv : 0 < v) (hvy : v ≤ y) :
    verticalSum bs f x v ≤ verticalSum bs f x y := by
  have hj := (testNonneg_iff_jet bs 0 f).mp ht x
  have hd := shiftedProduct_differentiable bs 0 hf.1 x
  have h := hj.disk hd v y (by rw [Complex.norm_of_nonneg hv.le]; exact hvy)
  have he : logModulus (shiftedProduct bs 0 f x) v ≤ logModulus (shiftedProduct bs 0 f x) y :=
    ENNReal.log_monotone (ENNReal.ofReal_le_ofReal (h.trans (Complex.re_le_norm _)))
  rw [verticalSum_log ht hb hf h0 x hv, verticalSum_log ht hb hf h0 x (hv.trans_le hvy),
    EReal.coe_le_coe_iff] at he
  exact le_of_mul_le_mul_left he zero_lt_two

theorem sum_lower {cs : List ℝ} {v : ℝ → ℝ} {B : ℝ} (h : ∀ b ∈ cs, -B ≤ v b) :
    -(cs.length : ℝ) * B ≤ (cs.map v).sum := by
  induction cs with
  | nil => simp
  | cons b cs ih =>
    have h₁ := h b (by simp)
    have h₂ := ih fun c hc => h c (List.mem_cons_of_mem b hc)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
    linarith

/-- One largest term is kept explicitly. If it is negative, all its
duplicates are already bounded above by the nonnegative budget M. -/
theorem sum_upper_at_one {cs : List ℝ} {v : ℝ → ℝ} {M : ℝ}
    (h1 : (1 : ℝ) ∈ cs) (hM : 0 ≤ M) (h : ∀ b ∈ cs, v b ≤ M) :
    (cs.map v).sum ≤ v 1 + (cs.length : ℝ) * M := by
  obtain ⟨l, r, rfl⟩ := List.append_of_mem h1
  have aux (t : List ℝ) (ht : ∀ b ∈ t, v b ≤ M) : (t.map v).sum ≤ (t.length : ℝ) * M := by
    induction t with
    | nil => simp
    | cons b t ih =>
      have h₁ := ht b (by simp)
      have h₂ := ih fun c hc => ht c (List.mem_cons_of_mem b hc)
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
      linarith
  have hl := aux l fun b hb => h b (by simp [hb])
  have hr := aux r fun b hb => h b (by simp [hb])
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons,
    List.length_append, List.length_cons, Nat.cast_add, Nat.cast_one]
  linarith

end
end Recurrence
end NeonLean
