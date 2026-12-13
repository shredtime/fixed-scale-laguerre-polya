module

public import NeonLean.Approximation
public import NeonLean.Products

/-! V5 §1. Passing each coefficient inequality to a locally uniform limit. -/

@[expose] public section

namespace NeonLean

open Filter Topology
noncomputable section

/-- The affine substitutions and the fixed finite product respect locally
uniform convergence, including at centers where the constant factor is zero. -/
theorem shiftedProduct_locallyUniformly {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hlim : TendstoLocallyUniformly F f atTop) (hf : Differentiable ℂ f)
    (bs : List ℝ) (r : ℕ) (x : ℝ) :
    TendstoLocallyUniformly (fun n => shiftedProduct bs r (F n) x)
      (shiftedProduct bs r f x) atTop := by
  induction bs with
  | nil =>
    have hnil (g : ℂ → ℂ) : shiftedProduct [] r g x =
        (fun _ : ℂ => g x ^ (2 * r)) := by
      funext w
      simp [shiftedProduct]
    simp only [hnil]
    have hx := (tendstoLocallyUniformlyOn_univ.mpr hlim).tendsto_at (Set.mem_univ (x : ℂ))
    exact (hx.pow (2 * r)).tendstoUniformly_const.tendstoLocallyUniformly
  | cons b bs ih =>
    let plus := fun w : ℂ => (x : ℂ) + Complex.I * b * w
    let minus := fun w : ℂ => (x : ℂ) - Complex.I * b * w
    have hp : Continuous plus := by unfold plus; fun_prop
    have hm : Continuous minus := by unfold minus; fun_prop
    have hpair := (hlim.comp plus hp).mul₀ (hlim.comp minus hm)
      (hf.continuous.comp hp) (hf.continuous.comp hm)
    have split (g : ℂ → ℂ) : shiftedProduct (b :: bs) r g x =
        (fun w : ℂ => g (plus w) * g (minus w)) * shiftedProduct bs r g x :=
      funext (shiftedProduct_cons b bs r g x)
    simp only [split]
    exact hpair.mul₀ ih ((hf.continuous.comp hp).mul (hf.continuous.comp hm))
      (shiftedProduct_differentiable bs r hf x).continuous

/-- Iterating the holomorphic locally uniform limit theorem. -/
theorem iteratedDeriv_locallyUniformly {ι : Type*} {L : Filter ι} {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    (hlim : TendstoLocallyUniformly F f L) (hF : ∀ n, Differentiable ℂ (F n)) (k : ℕ) :
    TendstoLocallyUniformly (fun n => iteratedDeriv k (F n)) (iteratedDeriv k f) L := by
  induction k generalizing F f with
  | zero => simpa only [iteratedDeriv_zero] using hlim
  | succ k ih =>
    have hderiv := (tendstoLocallyUniformlyOn_univ.mpr hlim).deriv
      (.of_forall fun n => (hF n).differentiableOn) isOpen_univ
    simp only [iteratedDeriv_succ']
    exact ih (tendstoLocallyUniformlyOn_univ.mp hderiv) (fun n => (hF n).deriv)

theorem cardonCoeff_tendsto {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hlim : TendstoLocallyUniformly F f atTop) (hF : ∀ n, Differentiable ℂ (F n))
    (hf : Differentiable ℂ f) (bs : List ℝ) (r : ℕ) (x : ℝ) (k : ℕ) :
    Tendsto (fun n => cardonCoeff bs r (F n) x k) atTop (𝓝 (cardonCoeff bs r f x k)) := by
  have h := iteratedDeriv_locallyUniformly (shiftedProduct_locallyUniformly hlim hf bs r x)
    (fun n => shiftedProduct_differentiable bs r (hF n) x) (2 * k)
  exact ((tendstoLocallyUniformlyOn_univ.mpr h).tendsto_at
    (Set.mem_univ (0 : ℂ))).div_const (Nat.factorial (2 * k) : ℂ)

/-- Both nonnegativity and reality of each coefficient pass to the limit. -/
theorem testNonneg_of_locallyUniformly {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hlim : TendstoLocallyUniformly F f atTop) (hF : ∀ n, Differentiable ℂ (F n))
    (hf : Differentiable ℂ f) {bs : List ℝ} {r : ℕ} (h : ∀ n, TestNonneg bs r (F n)) :
    TestNonneg bs r f := by
  intro x k
  have hc := cardonCoeff_tendsto hlim hF hf bs r x k
  constructor
  · exact ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hc)
      (.of_forall fun n => (h n x k).1)
  · exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hc)
      (tendsto_const_nhds.congr' (.of_forall fun n => (h n x k).2.symm))

/-- Reduction of necessity to the real-rooted polynomial case, which is the
explicit hypothesis `hpoly`. No growth bound or restriction on the centers. -/
theorem InLP.testNonneg_of_polynomial {bs : List ℝ} {r : ℕ} {f : ℂ → ℂ}
    (hf : InLP f) (hpoly : ∀ p : Polynomial ℝ, IsRealRooted p → TestNonneg bs r (evalComplex p)) :
    TestNonneg bs r f := by
  obtain ⟨p, hp, hlim⟩ := inLP_iff_locallyUniformly.mp hf
  exact testNonneg_of_locallyUniformly hlim (fun n => (evalComplex_isRealEntire (p n)).1)
    hf.isRealEntire.1 (fun n => hpoly (p n) (hp n))

end
end NeonLean
