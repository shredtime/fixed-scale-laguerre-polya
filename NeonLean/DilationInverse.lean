module

public import Mathlib

@[expose] public section

/-! A local inverse estimate for a positive sum of dilations. The multiplier
in degree n is the sum of the nth powers of all scales, with repetitions. -/
namespace NeonLean.Comparison
open Metric
noncomputable section

private theorem scaled_norm_le {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (w : ℂ) :
    ‖(b : ℂ) * w‖ ≤ ‖w‖ := by
  rw [norm_mul, Complex.norm_of_nonneg hb.le]
  exact mul_le_of_le_one_left (norm_nonneg w) hb'

/-- The local chain rule and the list sum give the exact multiplier, including
the constant term. The proof uses only analyticity on a neighborhood of the disk. -/
theorem dilation_derivatives {bs : List ℝ} (hp : ∀ b ∈ bs, 0 < b)
    (hle : ∀ b ∈ bs, b ≤ 1) {t : ℝ} (ht : 0 < t) {h : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (closedBall 0 t)) :
    let G := fun z : ℂ => (bs.map (fun b : ℝ => h ((b : ℂ) * z))).sum
    AnalyticOnNhd ℂ G (closedBall 0 t) ∧
      ∀ n : ℕ, iteratedDeriv n G 0 =
        ((bs.map (fun b => b ^ n)).sum : ℝ) * iteratedDeriv n h 0 := by
  induction bs with
  | nil =>
    refine ⟨analyticOnNhd_const, ?_⟩
    intro n
    change iteratedDeriv n (fun _ : ℂ => (0 : ℂ)) 0 = ((0 : ℝ) : ℂ) * _
    rw [iteratedDeriv_const]
    simp
  | cons b bs ih =>
    have hb := hp b (by simp)
    have hb' := hle b (by simp)
    have hsub : Set.MapsTo (fun z : ℂ => (b : ℂ) * z) (closedBall 0 t) (closedBall 0 t) :=
      fun z hz => mem_closedBall_zero_iff.mpr
        ((scaled_norm_le hb hb' z).trans (mem_closedBall_zero_iff.mp hz))
    have hbA : AnalyticOnNhd ℂ (fun z : ℂ => h ((b : ℂ) * z)) (closedBall 0 t) :=
      hh.comp (analyticOnNhd_const.mul analyticOnNhd_id) hsub
    obtain ⟨hA, hD⟩ := ih (fun a ha => hp a (List.mem_cons_of_mem b ha))
      (fun a ha => hle a (List.mem_cons_of_mem b ha))
    refine ⟨hbA.fun_add hA, ?_⟩
    intro n
    have hzero := mem_ball_self (x := (0 : ℂ)) ht
    have hs : Set.MapsTo (fun z : ℂ => (b : ℂ) * z) (ball 0 t) (ball 0 t) :=
      fun z hz => mem_ball_zero_iff.mpr
        ((scaled_norm_le hb hb' z).trans_lt (mem_ball_zero_iff.mp hz))
    have hd := iteratedDerivWithin_comp_const_smul (n := n) hzero isOpen_ball.uniqueDiffOn
      ((hh.mono ball_subset_closedBall).contDiffOn isOpen_ball.uniqueDiffOn) (b : ℂ) hs
    rw [mul_zero, iteratedDerivWithin_of_isOpen isOpen_ball hzero,
      iteratedDerivWithin_of_isOpen isOpen_ball hzero, smul_eq_mul] at hd
    have hz := ball_subset_closedBall hzero
    simp only [List.map_cons, List.sum_cons]
    rw [iteratedDeriv_fun_add (hbA _ hz).contDiffAt (hA _ hz).contDiffAt,
      hd, hD n, Complex.ofReal_add, Complex.ofReal_pow, add_mul]

/-- Recover h on the inner disk from a bound for its dilation sum on a larger
circle. The scale 1 makes every coefficient multiplier at least 1. -/
theorem dilation_inverse {bs : List ℝ} (hp : ∀ b ∈ bs, 0 < b) (hle : ∀ b ∈ bs, b ≤ 1)
    (htop : 1 ∈ bs) {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B) {h : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (closedBall 0 (5*R/4)))
    (hub : ∀ z ∈ sphere (0 : ℂ) (5*R/4), ‖(bs.map (fun b : ℝ => h ((b : ℂ)*z))).sum‖ ≤ B)
    {z : ℂ} (hz : ‖z‖ ≤ R) : ‖h z‖ ≤ 5*B := by
  let t := 5*R/4
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨hG, hD⟩ := dilation_derivatives hp hle ht hh
  have hd (n : ℕ) : ‖iteratedDeriv n h 0‖ ≤ n.factorial * B / t ^ n := by
    have hw : 1 ≤ (bs.map (fun b => b ^ n)).sum := by
      refine List.single_le_sum ?_ 1 ?_
      · intro x hx
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
        exact pow_nonneg (hp b hb).le n
      · exact List.mem_map.mpr ⟨1, htop, one_pow _⟩
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n ht
      (hG.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl hub
    rw [hD n, norm_mul, Complex.norm_of_nonneg (zero_le_one.trans hw)] at hc
    exact (le_mul_of_one_le_left (norm_nonneg _) hw).trans hc
  have hzt : z ∈ ball (0 : ℂ) t :=
    mem_ball_zero_iff.mpr (hz.trans_lt (by unfold t; linarith))
  have htay := Complex.hasSum_taylorSeries_on_ball
    (hh.differentiableOn.mono ball_subset_closedBall) hzt
  have hgeo : HasSum (fun n : ℕ => B * (4/5 : ℝ)^n) (5 * B) := by
    convert (hasSum_geometric_of_lt_one (r := (4/5 : ℝ)) (by norm_num)
      (by norm_num)).mul_left B using 1
    ring
  refine htay.norm_le_of_bounded hgeo ?_
  intro n
  rw [sub_zero, norm_smul, norm_smul, norm_inv, Complex.norm_natCast, norm_pow]
  have hn : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  calc
    _ ≤ (n.factorial : ℝ)⁻¹ * (R ^ n * (n.factorial * B / t ^ n)) := by
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (hd n) (by positivity)).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz n)
            (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hB) (pow_nonneg ht.le _)))) (by positivity)
    _ = B * (R / t) ^ n := by rw [div_pow R t]; field_simp
    _ = B * (4/5 : ℝ)^n := by rw [show R / t = 4/5 by unfold t; field_simp]

end
end NeonLean.Comparison
