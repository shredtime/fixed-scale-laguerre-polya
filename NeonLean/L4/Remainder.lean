module

public import NeonLean.L3

@[expose] public section

/-! Fourth-order control of the remainder of an even logarithm at one fixed
center. The domains of holomorphicity grow with the cutoff, and the upper
bounds are imposed only on the real part. -/
namespace NeonLean.L4

open Filter Metric
open scoped Topology
noncomputable section

private theorem even_taylor_tail {F : ℂ → ℂ} {t R B : ℝ}
    (ht : 0 < t) (hR : 2 * R ≤ t) (hB : 0 ≤ B)
    (hd : DifferentiableOn ℂ F (closedBall 0 t)) (h0 : F 0 = 0)
    (he : Function.Even F) (hb : ∀ w ∈ sphere (0 : ℂ) t, ‖F w‖ ≤ B)
    {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖F z - deriv (deriv F) 0 / 2 * z ^ 2‖ ≤ 2 * B * (R / t) ^ 4 := by
  have hp : 0 ≤ R := (norm_nonneg _).trans hz
  have hzt : z ∈ ball (0 : ℂ) t := mem_ball_zero_iff.mpr (by linarith)
  have htay := (hasSum_nat_add_iff' 4).mpr
    (Complex.hasSum_taylorSeries_on_ball (hd.mono ball_subset_closedBall) hzt)
  have hfirst : (∑ i ∈ Finset.range 4, (i.factorial : ℂ)⁻¹ •
      (z - 0) ^ i • iteratedDeriv i F 0) = deriv (deriv F) 0 / 2 * z ^ 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero,
      odd_deriv_zero he (show Odd 1 from ⟨0, rfl⟩), odd_deriv_zero he (show Odd 3 from ⟨1, rfl⟩),
      iteratedDeriv_zero, h0, smul_eq_mul]
    norm_num [iteratedDeriv_succ, Nat.factorial]
    ring
  rw [hfirst] at htay
  have hgeo : HasSum (fun n : ℕ => B * (R / t) ^ 4 * (1/2 : ℝ) ^ n)
      (2 * B * (R / t) ^ 4) := by
    convert (hasSum_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num)
      (by norm_num)).mul_left (B * (R / t) ^ 4) using 1
    ring
  refine htay.norm_le_of_bounded hgeo ?_
  intro n
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (n + 4) ht
    (hd.mono closure_ball_subset_closedBall).diffContOnCl hb
  rw [sub_zero, norm_smul, norm_smul, norm_inv, Complex.norm_natCast, norm_pow]
  have hn : 0 < ((n + 4).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  calc
    _ ≤ ((n + 4).factorial : ℝ)⁻¹ *
        (R ^ (n + 4) * (((n + 4).factorial : ℝ) * B / t ^ (n + 4))) := by
      gcongr
    _ = B * (R / t) ^ (n + 4) := by rw [div_pow]; field_simp
    _ = B * (R / t) ^ 4 * (R / t) ^ n := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ ht).mpr (by linarith : R ≤ 1/2 * t)) n)
      (by positivity)

/-- Borel–Carathéodory at half radius and a Cauchy estimate on that circle
give a fourth-order bound. Adding one to the real-part majorant handles
the constant function without a strict positivity assumption. -/
theorem even_remainder_bound {F : ℂ → ℂ} {N R M : ℝ}
    (hN : 0 < N) (hR : 8 * R ≤ N) (hd : DifferentiableOn ℂ F (ball 0 (N / 2)))
    (h0 : F 0 = 0) (he : Function.Even F)
    (hu : ∀ w ∈ ball (0 : ℂ) (N / 2), (F w).re ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖F z - deriv (deriv F) 0 / 2 * z ^ 2‖ ≤ (M / N ^ 4 + (N ^ 4)⁻¹) * (4 * (4 * R) ^ 4) := by
  have hM : 0 ≤ M := by simpa [h0] using hu 0 (mem_ball_self (half_pos hN))
  have hsub : closedBall (0 : ℂ) (N / 4) ⊆ ball 0 (N / 2) :=
    closedBall_subset_ball (by linarith)
  have hb (w : ℂ) (hw : w ∈ sphere (0 : ℂ) (N / 4)) : ‖F w‖ ≤ 2 * (M + 1) := by
    have hw' := hsub (sphere_subset_closedBall hw)
    have hc := Complex.borelCaratheodory_zero (by positivity : 0 < M + 1) hd
      (fun x hx => le_trans (hu x hx) (le_add_of_nonneg_right zero_le_one))
      (half_pos hN) hw' h0
    rw [mem_sphere_zero_iff_norm.mp hw] at hc
    exact hc.trans_eq (by rw [show N / 2 - N / 4 = N / 4 by ring]; field_simp)
  refine (even_taylor_tail (by positivity : 0 < N / 4) (by linarith : 2 * R ≤ N / 4)
    (by positivity) (hd.mono hsub) h0 he hb hz).trans_eq ?_
  field_simp
  ring

private theorem subtract_second {F : ℂ → ℂ} {z : ℂ} (ha : AnalyticAt ℂ F z) (c : ℂ) :
    deriv (deriv (fun w => F w - c / 2 * w ^ 2)) z = deriv (deriv F) z - c := by
  have h2 (g : ℂ → ℂ) : deriv (deriv g) = iteratedDeriv 2 g := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  rw [h2, h2 F, iteratedDeriv_fun_sub ha.contDiffAt (by fun_prop),
    iteratedDeriv_const_mul_field _ (fun w : ℂ => w ^ 2), iteratedDeriv_pow]
  norm_num [Nat.descFactorial]

/-- The error is small locally uniformly on the plane, including at points
which may have been removed zeros. For differentiation use a fixed open
neighborhood and discard finitely many cutoffs before applying Weierstrass. -/
theorem even_remainder {H : ℕ → ℂ → ℂ} {M : ℕ → ℝ}
    (hm : Tendsto (fun n : ℕ => M n / ((n : ℝ) + 1) ^ 4) atTop (𝓝 0))
    (h : ∀ᶠ n : ℕ in atTop, DifferentiableOn ℂ (H n) (ball 0 (((n : ℝ) + 1) / 2)) ∧
      H n 0 = 0 ∧ Function.Even (H n) ∧
      ∀ z ∈ ball (0 : ℂ) (((n : ℝ) + 1) / 2), (H n z).re ≤ M n) :
    TendstoLocallyUniformlyOn (fun n z => H n z - deriv (deriv (H n)) 0 / 2 * z ^ 2)
      (fun _ => 0) atTop Set.univ ∧
    ∀ z, Tendsto (fun n => deriv (deriv (H n)) z - deriv (deriv (H n)) 0) atTop (𝓝 0) := by
  let E (n : ℕ) (z : ℂ) := H n z - deriv (deriv (H n)) 0 / 2 * z ^ 2
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n : ℕ => (((n : ℝ) + 1) ^ 4)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp ht)
  have hl : TendstoLocallyUniformlyOn E (fun _ => 0) atTop Set.univ := by
    apply Metric.tendstoLocallyUniformlyOn_iff.mpr
    intro ε hε z _
    let R := ‖z‖ + 1
    have hz : z ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (lt_add_of_pos_right _ one_pos)
    refine ⟨ball 0 R, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz), ?_⟩
    have hu : Tendsto (fun n => (M n / ((n : ℝ) + 1) ^ 4 + (((n : ℝ) + 1) ^ 4)⁻¹) *
        (4 * (4 * R) ^ 4)) atTop (𝓝 0) := by
      simpa only [add_zero, zero_mul] using (hm.add hi).mul_const (4 * (4 * R) ^ 4)
    filter_upwards [h, ht.eventually (eventually_ge_atTop (8 * R)),
        hu.eventually (gt_mem_nhds hε)] with n hn hR hb
    intro w hw
    rw [dist_zero_left]
    exact (even_remainder_bound (by positivity : 0 < (n : ℝ) + 1) hR hn.1 hn.2.1 hn.2.2.1
      hn.2.2.2 (mem_ball_zero_iff.mp hw).le).trans_lt hb
  refine ⟨hl, ?_⟩
  intro z
  let R := ‖z‖ + 1
  have hz : z ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (lt_add_of_pos_right _ one_pos)
  have hd : ∀ᶠ n in atTop, DifferentiableOn ℂ (H n) (ball 0 R) := by
    filter_upwards [h, ht.eventually (eventually_ge_atTop (2 * R))] with n hn hR
    exact hn.1.mono (ball_subset_ball (by linarith))
  have he : ∀ᶠ n in atTop, DifferentiableOn ℂ (E n) (ball 0 R) :=
    hd.mono (fun n hn => hn.fun_sub (by fun_prop))
  have hlim := ((hl.mono (Set.subset_univ (ball 0 R))).deriv he isOpen_ball).deriv
    (he.mono fun _ hh => hh.deriv isOpen_ball) isOpen_ball
  have hv : Tendsto (fun n => deriv (deriv (E n)) z) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, deriv_const'] using hlim.tendsto_at hz
  refine hv.congr' ?_
  filter_upwards [hd] with n hn
  exact subtract_second (hn.analyticOnNhd isOpen_ball z hz) _

end
end NeonLean.L4
