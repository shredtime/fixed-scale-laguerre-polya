module

public import NeonLean.L4.Base

@[expose] public section

/-! Removing a common finite set of real zeros. The normalized meromorphic quotient
is taken on the whole plane. The exact order calculation controls its values even
at repeated zeros on the boundary of a cutoff disk. -/
namespace NeonLean.L4
open Filter Metric MeromorphicOn InnerProductSpace
open scoped Topology

variable {f : ℂ → ℂ}

private theorem finite_order_at (hf : Differentiable ℂ f) (h0 : f 0 = 1) (z : ℂ) :
    meromorphicOrderAt f z = (analyticOrderNatAt f z : WithTop ℤ) := by
  have hn : analyticOrderAt f z ≠ ⊤ := by
    intro ht
    have he := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z hf.analyticAt).mp ht
    simp [he] at h0
  rw [(hf.analyticAt z).meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hn,
    ENat.map_natCast, WithTop.coe_natCast]

/-- The common multiplicity is the finite order of vanishing, without loss in
the conversion from a meromorphic order to a natural exponent. -/
theorem Cutoff.mult_eq_analyticOrder (a : Cutoff f) (hf : IsRealEntire f) (h0 : f 0 = 1)
    (t : ℝ) : (a.m t : ℕ∞) = analyticOrderAt f (t : ℂ) := by
  have hn : analyticOrderAt f (t : ℂ) ≠ ⊤ := by
    intro ht
    have he := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero (t : ℂ) hf.1.analyticAt).mp ht
    simp [he] at h0
  rw [a.mult, finite_order_at hf.1 h0, WithTop.untop₀_natCast, Int.toNat_natCast,
    Nat.cast_analyticOrderNatAt hn]

theorem Cutoff.mult_pos_iff (a : Cutoff f) (hf : IsRealEntire f) (h0 : f 0 = 1)
    (t : ℝ) : 0 < a.m t ↔ f t = 0 := by
  rw [Nat.pos_iff_ne_zero, ← (hf.1.analyticAt (t : ℂ)).analyticOrderAt_ne_zero,
    ← a.mult_eq_analyticOrder hf h0 t]
  simp

/-- Signed zeros equidistant from a center contribute additively. At x = 0
this is the multiplicity convention identifying the two V5 zero lists. -/
theorem Cutoff.pair_multiplicity (a : Cutoff f) (hf : IsRealEntire f) (h0 : f 0 = 1)
    (x : ℝ) (hx : f x ≠ 0) (t : ℝ) :
    analyticOrderAt (normalizedPair f x) (t : ℂ) =
      ((a.m (x+t) + a.m (x-t) : ℕ) : ℕ∞) := by
  let p : ℂ → ℂ := fun z => z + x
  let q : ℂ → ℂ := fun z => -z + x
  let c : ℂ := (f x)⁻¹
  have hc : c ≠ 0 := inv_ne_zero hx
  have hp : AnalyticAt ℂ p (t : ℂ) := analyticAt_id.add analyticAt_const
  have hq : AnalyticAt ℂ q (t : ℂ) := analyticAt_id.neg.add analyticAt_const
  have hdp : deriv p (t : ℂ) ≠ 0 := by
    rw [show deriv p (t : ℂ) = 1 from ((hasDerivAt_id' (t : ℂ)).add_const (x : ℂ)).deriv]
    exact one_ne_zero
  have hdq : deriv q (t : ℂ) ≠ 0 := by
    rw [show deriv q (t : ℂ) = -1 from
      ((hasDerivAt_id' (t : ℂ)).neg.add_const (x : ℂ)).deriv]
    exact neg_ne_zero.mpr one_ne_zero
  have he : normalizedPair f x = ((f ∘ p) * (fun _ => c)) * ((f ∘ q) * (fun _ => c)) := by
    funext z
    simp [normalizedPair, p, q, c, div_eq_mul_inv]
  have hfp : AnalyticAt ℂ (f ∘ p) (t : ℂ) := (hf.1.analyticAt _).comp hp
  have hfq : AnalyticAt ℂ (f ∘ q) (t : ℂ) := (hf.1.analyticAt _).comp hq
  rw [he, analyticOrderAt_mul (hfp.mul analyticAt_const) (hfq.mul analyticAt_const),
    analyticOrderAt_mul_const hfp, analyticOrderAt_mul_const hfq, ite_eq_right hc, ite_eq_right hc,
    analyticOrderAt_comp_of_deriv_ne_zero hp hdp, analyticOrderAt_comp_of_deriv_ne_zero hq hdq,
    Nat.cast_add, a.mult_eq_analyticOrder hf h0, a.mult_eq_analyticOrder hf h0]
  simp only [p, q, Complex.ofReal_add, Complex.ofReal_neg, sub_eq_add_neg, add_comm]

private theorem finite_real_zeros (hf : Differentiable ℂ f) (h0 : f 0 = 1) (R : ℝ) :
    {t : ℝ | f (t : ℂ) = 0 ∧ |t| ≤ R}.Finite := by
  let D := divisor f (closedBall 0 R)
  have hd := D.finiteSupport (isCompact_closedBall ..)
  refine (hd.preimage Complex.ofReal_injective.injOn).subset ?_
  intro t ht
  have hm : MeromorphicOn f (closedBall 0 R) := fun z _ => (hf.analyticAt z).meromorphicAt
  have ht' : (t : ℂ) ∈ closedBall (0 : ℂ) R := by
    simpa only [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs] using ht.2
  change divisor f (closedBall 0 R) ↑t ≠ 0
  rw [hm.divisor_apply ht', finite_order_at hf h0, WithTop.untop₀_natCast]
  intro h
  have he : meromorphicOrderAt f t = 0 := by
    rw [finite_order_at hf h0, ← WithTop.coe_natCast, h, WithTop.coe_zero]
  exact (hf.analyticAt _).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp he ht.1

private theorem linear_order {t : ℝ} (ht : t ≠ 0) :
    meromorphicOrderAt (fun z : ℂ => 1 - z / (t : ℂ)) (t : ℂ) = 1 := by
  have ht' := Complex.ofReal_ne_zero.mpr ht
  have he : (fun z : ℂ => 1 - z / (t : ℂ)) =
      (fun _ => -(↑t : ℂ)⁻¹) * (fun z : ℂ => z - ↑t) := by
    funext z
    rw [Pi.mul_apply]
    field_simp
    ring
  rw [he, meromorphicOrderAt_mul_of_ne_zero analyticAt_const
    (show -(↑t : ℂ)⁻¹ ≠ 0 from neg_ne_zero.mpr (inv_ne_zero ht')),
    meromorphicOrderAt_id_sub_const]

private theorem product_order {F : Finset ℝ} (hF : ∀ t ∈ F, t ≠ 0)
    (m : ℝ → ℕ) {t : ℝ} (ht : t ∈ F) :
    meromorphicOrderAt (Q F m) (t : ℂ) = (m t : WithTop ℤ) := by
  classical
  let L (a : ℝ) (z : ℂ) := 1 - z / (a : ℂ)
  have ha (a : ℝ) : AnalyticAt ℂ (L a) (t : ℂ) :=
    analyticAt_const.sub analyticAt_id.div_const
  change meromorphicOrderAt (fun z => ∏ a ∈ F, ((L a) ^ (m a)) z) (t : ℂ) = _
  rw [meromorphicOrderAt_fun_prod (s := F) (f := fun a => (L a) ^ (m a))
    (fun a _ => ((ha a).pow _).meromorphicAt), Finset.sum_eq_single_of_mem t ht]
  · rw [meromorphicOrderAt_pow (ha t).meromorphicAt]
    simp only [L, linear_order (hF t ht), mul_one]
  intro a ha' hne
  rw [meromorphicOrderAt_pow (ha a).meromorphicAt,
    (ha a).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr, mul_zero]
  unfold L
  exact sub_ne_zero.mpr (Ne.symm (fun h => hne (Complex.ofReal_injective
    ((div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr (hF a ha'))).mp h).symm)))

private theorem extract_entire (hf : Differentiable ℂ f) (h0 : f 0 = 1)
    (hz : ∀ z : ℂ, f z = 0 → z.im = 0) {R : ℝ} {F : Finset ℝ}
    (hF : ∀ t : ℝ, t ∈ F ↔ f t = 0 ∧ |t| ≤ R) :
    let m := fun t : ℝ => (meromorphicOrderAt f (t : ℂ)).untop₀.toNat
    ∃ K : ℂ → ℂ, Differentiable ℂ K ∧ (∀ z, f z = Q F m z * K z) ∧
      K 0 = 1 ∧ ∀ z ∈ closedBall (0 : ℂ) R, K z ≠ 0 := by
  intro m
  have hn (t : ℝ) (ht : t ∈ F) : t ≠ 0 := by
    rintro rfl
    simpa [h0] using ((hF 0).mp ht).1
  let q := Q F m
  have hqd : Differentiable ℂ q := by unfold q Q; fun_prop
  have hqa := hqd.analyticAt
  have hq (z : ℂ) (hg : ∀ t ∈ F, z ≠ (t : ℂ)) : q z ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun t ht => pow_ne_zero _ ?_
    exact sub_ne_zero.mpr (Ne.symm fun h => hg t ht
      ((div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr (hn t ht))).mp h))
  have hm : MeromorphicOn (f / q) Set.univ :=
    (show MeromorphicOn f Set.univ from fun z _ => (hf.analyticAt z).meromorphicAt).div
      (fun z _ => (hqa z).meromorphicAt)
  let K := toMeromorphicNFOn (f / q) Set.univ
  have hnf : MeromorphicNFOn K Set.univ := meromorphicNFOn_toMeromorphicNFOn _ _
  have hord (z : ℂ) : meromorphicOrderAt K z =
      meromorphicOrderAt f z - meromorphicOrderAt q z := by
    rw [show meromorphicOrderAt K z = meromorphicOrderAt (f / q) z from
      meromorphicOrderAt_toMeromorphicNFOn hm (Set.mem_univ z),
      meromorphicOrderAt_div (hf.analyticAt _).meromorphicAt (hqa _).meromorphicAt]
  have hpoint (z : ℂ) (hz' : q z ≠ 0) : meromorphicOrderAt q z = 0 :=
    (hqa _).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hz'
  have hinside (z : ℂ) (hzR : z ∈ closedBall (0 : ℂ) R) : meromorphicOrderAt K z = 0 := by
    rw [hord]
    by_cases h : f z = 0
    · have he : (z.re : ℂ) = z := Complex.ext rfl (hz z h).symm
      have ht : z.re ∈ F := by
        refine (hF _).mpr ⟨by rwa [he], ?_⟩
        rw [← Real.norm_eq_abs, ← Complex.norm_real, he]
        exact mem_closedBall_zero_iff.mp hzR
      have hqord : meromorphicOrderAt q z = meromorphicOrderAt f z := by
        have hm' : m z.re = analyticOrderNatAt f z := by
          simp only [m, he, finite_order_at hf h0, WithTop.untop₀_natCast, Int.toNat_natCast]
        simpa only [he, hm', finite_order_at hf h0, q] using product_order hn m ht
      rw [hqord, finite_order_at hf h0, ← WithTop.coe_natCast,
        ← WithTop.LinearOrderedAddCommGroup.coe_sub, sub_self,
        WithTop.coe_zero]
    · have hne : q z ≠ 0 := hq z fun t ht he => h (he.symm ▸ ((hF _).mp ht).1)
      rw [hpoint z hne, (hf.analyticAt z).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr h,
        sub_zero]
  have hk : Differentiable ℂ K := by
    intro z
    apply AnalyticAt.differentiableAt
    apply (hnf (Set.mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    by_cases hd : z ∈ closedBall (0 : ℂ) R
    · exact (hinside z hd).ge
    have hne : q z ≠ 0 := by
      refine hq z fun t ht he => hd ?_
      rw [he, mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact ((hF _).mp ht).2
    rw [hord, hpoint z hne, sub_zero]
    exact (hf.analyticAt z).meromorphicNFAt.meromorphicOrderAt_nonneg_iff_analyticAt.mpr
      (hf.analyticAt z)
  have he (z : ℂ) : f z = q z * K z := by
    by_cases hqz : q z = 0
    · rw [hqz, zero_mul]
      by_contra h
      exact hq z (fun t ht he => h (he.symm ▸ ((hF _).mp ht).1)) hqz
    have ha : AnalyticAt ℂ (f / q) z := (hf.analyticAt z).div (hqa z) hqz
    unfold K
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hm (Set.mem_univ z),
      toMeromorphicNFAt_eq_self.mpr ha.meromorphicNFAt, Pi.div_apply, mul_div_cancel₀ _ hqz]
  exact ⟨K, hk, he, by simpa [q, Q, h0] using (he 0).symm,
    fun z h => (hnf (Set.mem_univ z)).meromorphicOrderAt_eq_zero_iff.mp (hinside z h)⟩

/-- Disk logarithm, following the local argument in docs/ReviewerProof.lean.
Normalize a harmonic conjugate of the log modulus at the origin.
The remaining analytic factor has constant modulus one and value one at zero. -/
private theorem normalized_log {s : ℝ} (hs : 0 < s) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (closedBall 0 s)) (h0 : g 0 = 1)
    (hn : ∀ z ∈ closedBall (0 : ℂ) s, g z ≠ 0) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (ball 0 s) ∧ h 0 = 0 ∧
      ∀ z ∈ ball (0 : ℂ) s, Complex.exp (h z) = g z := by
  have hzero : (0 : ℂ) ∈ ball (0 : ℂ) s := mem_ball_self hs
  have hu : HarmonicOnNhd (fun z => Real.log ‖g z‖) (ball (0 : ℂ) s) :=
    fun z hz => (hg z (ball_subset_closedBall hz)).harmonicAt_log_norm
      (hn z (ball_subset_closedBall hz))
  obtain ⟨F, hF, he⟩ := hu.exists_analyticOnNhd_ball_re_eq
  let h : ℂ → ℂ := fun z => F z - F 0
  have hh : AnalyticOnNhd ℂ h (ball 0 s) := hF.sub analyticOnNhd_const
  have hbase : h 0 = 0 := sub_self _
  have hF0 : (F 0).re = 0 := by simpa [h0] using he hzero
  let q : ℂ → ℂ := fun z => g z / Complex.exp (h z)
  have hq : DifferentiableOn ℂ q (ball 0 s) :=
    (hg.mono ball_subset_closedBall).differentiableOn.div hh.differentiableOn.cexp
      (fun _ _ => Complex.exp_ne_zero _)
  have hq0 : q 0 = 1 := by simp [q, h0, hbase]
  have hm : IsMaxOn (norm ∘ q) (ball 0 s) 0 := by
    intro z hz
    change ‖q z‖ ≤ ‖q 0‖
    have hnz := norm_pos_iff.mpr (hn z (ball_subset_closedBall hz))
    have hlog : (F z).re = Real.log ‖g z‖ := he hz
    rw [hq0, norm_one]
    change ‖g z / Complex.exp (F z - F 0)‖ ≤ 1
    rw [norm_div, Complex.norm_exp, Complex.sub_re, hF0, sub_zero, hlog,
      Real.exp_log hnz, div_self hnz.ne']
  refine ⟨h, hh, hbase, ?_⟩
  intro z hz
  have hz1 : g z / Complex.exp (h z) = 1 :=
    (show q z = q 0 from Complex.eq_const_of_exists_max hq hzero hm hz).trans hq0
  exact ((div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp hz1).symm

/-- Common signed-zero cutoff for all centers. Every radius uses the same
multiplicity function. The analytic extension is normalized before taking a log. -/
theorem has_cutoff (hf : IsRealEntire f) (h0 : f 0 = 1)
    (hz : ∀ z : ℂ, f z = 0 → z.im = 0) :
    ∃ c : Cutoff f, ∀ n, ∀ z ∈ closedBall (0 : ℂ) (rad n), c.K n z ≠ 0 := by
  classical
  let F (n : ℕ) := (finite_real_zeros hf.1 h0 (rad n)).toFinset
  let m (t : ℝ) := (meromorphicOrderAt f (t : ℂ)).untop₀.toNat
  have hF (n : ℕ) (t : ℝ) : t ∈ F n ↔ f t = 0 ∧ |t| ≤ rad n := Set.Finite.mem_toFinset _
  choose K hK hfac hbase hn using fun n => extract_entire hf.1 h0 hz (hF n)
  have hrad (n : ℕ) : 0 < rad n := by unfold rad; positivity
  choose g hg hg0 he using fun n => normalized_log (hrad n) (g := K n)
    (fun z _ => (hK n).analyticAt z) (hbase n) (hn n)
  exact ⟨⟨F, m, K, g, hF, fun _ => rfl, hK, hfac,
    fun n => (hg n).differentiableOn, hg0, he⟩, hn⟩

noncomputable def cutoff (hf : IsRealEntire f) (h0 : f 0 = 1)
    (hz : ∀ z : ℂ, f z = 0 → z.im = 0) : Cutoff f :=
  (has_cutoff hf h0 hz).choose

theorem cutoff_nonzero (hf : IsRealEntire f) (h0 : f 0 = 1)
    (hz : ∀ z : ℂ, f z = 0 → z.im = 0) (n : ℕ) :
    ∀ z ∈ closedBall (0 : ℂ) (rad n), (cutoff hf h0 hz).K n z ≠ 0 :=
  (has_cutoff hf h0 hz).choose_spec n

end NeonLean.L4
