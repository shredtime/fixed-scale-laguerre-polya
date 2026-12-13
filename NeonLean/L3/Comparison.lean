module

public import Mathlib

@[expose] public section

/-! The local sub-mean criterion and harmonic comparison on arbitrary disks. -/
namespace NeonLean.L3
open Filter InnerProductSpace Metric
open scoped Topology ComplexConjugate

/-- Continuous, finite-valued subharmonicity on the plane, by the local
circle sub-mean criterion. -/
structure Subharmonic (u : ℂ → ℝ) : Prop where
  cont : Continuous u
  local_mean : ∀ z : ℂ, ∀ᶠ r : ℝ in 𝓝[>] 0, u z ≤ Real.circleAverage u z r

theorem local_mean_of_harmonic {u : ℂ → ℝ} {z : ℂ} (hu : HarmonicAt u z) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, u z ≤ Real.circleAverage u z r := by
  obtain ⟨ε, hε, hb⟩ := nhds_basis_closedBall.mem_iff.mp hu.eventually
  refine (nhdsGT_basis (0 : ℝ)).eventually_iff.mpr ⟨ε, hε, ?_⟩
  intro r hr
  have hh : HarmonicOnNhd u (closedBall z |r|) :=
    fun _ hz => hb (closedBall_subset_closedBall
      (show |r| ≤ ε by rw [abs_of_pos hr.1]; exact hr.2.le) hz)
  exact hh.circleAverage_eq.ge

/-- On a circle the squared distance to z agrees with an affine harmonic function.
Its value at the center exceeds the squared distance there by precisely r². -/
private theorem circle_square {x y z : ℂ} {r : ℝ} (hy : y ∈ sphere x r) :
    ‖y - z‖ ^ 2 = ‖x - z‖ ^ 2 + 2 * (conj (x-z) * (y-x)).re + r ^ 2 := by
  rw [← mem_sphere_iff_norm.mp hy]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring

/-- A strictly positive quadratic perturbation rules out an interior maximum
of the difference between a subharmonic and a harmonic function. -/
private theorem no_interior_max {u h : ℂ → ℝ} (hu : Subharmonic u)
    {z x : ℂ} {R ε : ℝ} (hε : 0 < ε) (hh : HarmonicOnNhd h (ball z R))
    (hx : x ∈ ball z R)
    (hm : IsMaxOn (fun y => u y - h y + ε * ‖y - z‖ ^ 2) (closedBall z R) x) :
    False := by
  obtain ⟨δ, hδ, hd⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hx)
  obtain ⟨r, hr, hs⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Set.Ioo 0 δ from
    (nhdsGT_basis (0 : ℝ)).mem_iff.mpr ⟨δ, hδ, Set.Subset.rfl⟩).and (hu.local_mean x)).exists
  have hsub : closedBall x |r| ⊆ ball z R :=
    (closedBall_subset_closedBall (by rw [abs_of_pos hr.1]; exact hr.2.le)).trans hd
  let M := u x - h x + ε * ‖x - z‖ ^ 2
  let H : ℂ → ℝ := fun y => h y + M -
    ε * (‖x - z‖ ^ 2 + 2 * (conj (x-z) * (y-x)).re + |r| ^ 2)
  have hH : HarmonicOnNhd H (closedBall x |r|) := by
    intro y hy
    have ha : AnalyticAt ℂ (fun w : ℂ => conj (x-z) * (w-x)) y :=
      analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
    exact ((hh y (hsub hy)).add (harmonicAt_const M)).sub
      ((((harmonicAt_const (‖x-z‖ ^ 2)).add
        (ha.harmonicAt_re.const_smul (c := 2))).add
          (harmonicAt_const (|r| ^ 2))).const_smul (c := ε))
  have hle : u x ≤ H x := by
    refine hs.trans ((Real.circleAverage_mono hu.cont.continuousOn.circleIntegrable'
      (hH.continuousOn.mono sphere_subset_closedBall).circleIntegrable' ?_).trans_eq
        hH.circleAverage_eq)
    intro y hy
    have hmy : u y - h y + ε * ‖y - z‖ ^ 2 ≤ M :=
      hm (ball_subset_closedBall (hsub (sphere_subset_closedBall hy)))
    unfold H
    rw [← circle_square hy]
    linarith only [hmy]
  simp only [H, M, sub_self, mul_zero, Complex.zero_re, add_zero] at hle
  linarith only [hle, mul_pos hε (sq_pos_of_pos (abs_pos.mpr hr.1.ne'))]

/-- Comparison with any harmonic function continuous up to the boundary of
a disk. The radius can be arbitrary. -/
theorem Subharmonic.compare {u h : ℂ → ℝ} (hu : Subharmonic u) {z : ℂ} {R : ℝ}
    (hc : ContinuousOn h (closedBall z R)) (hh : HarmonicOnNhd h (ball z R))
    (hle : ∀ w ∈ sphere z R, u w ≤ h w) :
    ∀ w ∈ closedBall z R, u w ≤ h w := by
  intro w hw
  by_contra! hbad
  let ε := (u w - h w) / (R ^ 2 + 1)
  have hε : 0 < ε := div_pos (sub_pos.mpr hbad) (by positivity)
  have hgap : ε * R ^ 2 < u w - h w := by
    have he : ε * (R ^ 2 + 1) = u w - h w := div_mul_cancel₀ _ (by positivity)
    linarith only [he, hε]
  let v := fun y => u y - h y + ε * ‖y - z‖ ^ 2
  have hv : ContinuousOn v (closedBall z R) :=
    (hu.cont.continuousOn.sub hc).add (show ContinuousOn
      (fun y : ℂ => ε * ‖y - z‖ ^ 2) _ from (by fun_prop))
  obtain ⟨x, hx, hm⟩ := (isCompact_closedBall z R).exists_isMaxOn ⟨w, hw⟩ hv
  refine no_interior_max hu hε hh ?_ hm
  refine mem_ball_iff_norm.mpr ((mem_closedBall_iff_norm.mp hx).lt_of_ne ?_)
  intro he
  have hxb := hle x (mem_sphere_iff_norm.mpr he)
  have hmx : v w ≤ v x := hm hw
  unfold v at hmx
  rw [he] at hmx
  linarith only [hmx, hxb, hgap, mul_nonneg hε.le (sq_nonneg ‖w - z‖)]

end NeonLean.L3
