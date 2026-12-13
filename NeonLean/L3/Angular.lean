module

public import NeonLean.L3.Tests
public import NeonLean.L3.Rotation

@[expose] public section

/-! Exclusion above order four by a strict second variation of the circle
comparison. All evaluation points have positive real part after rotation. -/
namespace NeonLean.L3
open Filter Topology
noncomputable section

/-- A differentiable real path equipped with its curvature at the origin. -/
private def Second (F : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ G : ℝ → ℝ, (∀ x : ℝ, HasDerivAt F (G x) x) ∧ HasDerivAt G c 0

private theorem Second.add {F H : ℝ → ℝ} {a b : ℝ} (hf : Second F a) (hh : Second H b) :
    Second (fun x => F x + H x) (a + b) := by
  obtain ⟨G, hG, hg⟩ := hf
  obtain ⟨K, hK, hk⟩ := hh
  exact ⟨fun x => G x + K x, fun x => (hG x).add (hK x), hg.add hk⟩

private theorem Second.sub {F H : ℝ → ℝ} {a b : ℝ} (hf : Second F a) (hh : Second H b) :
    Second (fun x => F x - H x) (a - b) := by
  obtain ⟨G, hG, hg⟩ := hf
  obtain ⟨K, hK, hk⟩ := hh
  exact ⟨fun x => G x - K x, fun x => (hG x).sub (hK x), hg.sub hk⟩

private theorem Second.not_max {F : ℝ → ℝ} {a : ℝ} (hf : Second F a) (ha : 0 < a)
    (hm : IsLocalMax F 0) : False := by
  obtain ⟨G, hG, hg⟩ := hf
  have hd : deriv F = G := funext fun x => (hG x).deriv
  have hp : 0 < deriv (deriv F) 0 := by rw [hd, hg.deriv]; exact ha
  have hmin := isLocalMin_of_deriv_deriv_pos hp hm.deriv_eq_zero (hG 0).continuousAt
  have hc : F =ᶠ[𝓝 0] fun _ => F 0 := by
    filter_upwards [hm, hmin] with x hx hy using le_antisymm hx hy
  rw [hc.deriv.deriv_eq] at hp
  simp at hp

private def ray (ρ A : ℝ) (z : ℂ) (x : ℝ) : ℝ :=
  (((z - Complex.I * x) ^ (ρ : ℂ)) * (A : ℂ)).re

private theorem ray_second {z : ℂ} (hz : 0 < z.re) (ρ A : ℝ) :
    Second (ray ρ A z) (-(ρ * (ρ - 1) * A) * (z ^ ((ρ : ℂ) - 2)).re) := by
  let X : ℂ → ℂ := fun x => z - Complex.I * x
  have hd (k : ℂ) (x : ℝ) : HasDerivAt (fun t : ℂ => X t ^ k)
      (k * X x ^ (k - 1) * -Complex.I) (x : ℂ) := by
    have he : HasDerivAt X (-Complex.I) (x : ℂ) := by
      simpa only [mul_one, id_eq] using
        (((hasDerivAt_id (x : ℂ)).const_mul Complex.I).const_sub z)
    apply he.cpow_const
    exact Or.inl (by simpa [X] using hz)
  refine ⟨fun x => ((ρ : ℂ) * X x ^ ((ρ : ℂ) - 1) * -Complex.I * (A : ℂ)).re, ?_, ?_⟩
  · exact fun x => ((hd (ρ : ℂ) x).mul_const (A : ℂ)).real_of_complex
  · have hh := (((hd ((ρ : ℂ) - 1) 0).const_mul (ρ : ℂ)).mul_const
      (-Complex.I) |>.mul_const (A : ℂ)).real_of_complex
    have he : (ρ : ℂ) * (((ρ : ℂ) - 1) * X 0 ^ ((ρ : ℂ) - 1 - 1) * -Complex.I) *
        -Complex.I * (A : ℂ) =
        ((-(ρ * (ρ - 1) * A) : ℝ) : ℂ) * (z ^ ((ρ : ℂ) - 2)) := by
      simp only [X, mul_zero, sub_zero, show (ρ : ℂ) - 1 - 1 = ρ - 2 by ring]
      push_cast
      linear_combination ((ρ : ℂ) * (ρ - 1) * (A : ℂ) * (z ^ ((ρ : ℂ) - 2))) *
        Complex.I_sq
    simp only [Complex.ofReal_zero, he, Complex.re_ofReal_mul] at hh
    exact hh

private theorem sum_second {D : ℝ → ℝ → ℝ}
    (hD : ∀ b : ℝ, 0 < b → D b 0 = 0 ∧ ∃ a, 0 < a ∧ Second (D b) a)
    (bs : List ℝ) (hb : ∀ b ∈ bs, 0 < b) :
    (bs.map (fun b => D b 0)).sum = 0 ∧ ∃ a, 0 ≤ a ∧ (bs ≠ [] → 0 < a) ∧
      Second (fun x => (bs.map (fun b => D b x)).sum) a := by
  induction bs with
  | nil =>
    exact ⟨rfl, 0, le_rfl, fun h => (h rfl).elim, fun _ => 0,
      fun x => hasDerivAt_const x 0, hasDerivAt_const 0 0⟩
  | cons b bs ih =>
    obtain ⟨he, a, ha, h⟩ := hD b (hb b (by simp))
    obtain ⟨ht, c, hc, _, hs⟩ := ih (fun d hd => hb d (List.mem_cons_of_mem _ hd))
    have hp := add_pos_of_pos_of_nonneg ha hc
    refine ⟨by rw [List.map_cons, List.sum_cons, he, ht, add_zero], a + c, hp.le, fun _ => hp, ?_⟩
    simpa only [List.map_cons, List.sum_cons] using h.add hs

private def difference (ρ A : ℝ) (w : ℂ) (b x : ℝ) : ℝ :=
  ray ρ A (b * w) x + ray ρ A (b * star w) x - (ray ρ A b x + ray ρ A b x)

private theorem difference_eq (ρ A : ℝ) (w : ℂ) (bs : List ℝ) (x : ℝ) :
    (bs.map (fun b => difference ρ A w b x)).sum =
      (bs.map (fun b : ℝ => ray ρ A (b * w) x + ray ρ A (b * star w) x)).sum -
        2 * (bs.map (fun b : ℝ => ray ρ A b x)).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [difference, List.map_cons, List.sum_cons]
    ring

/-- A positive power profile of order above four violates the circle comparison.
At rotation angle 2π/ρ the difference vanishes at zero but has positive second
derivative there, even after summing with all prescribed multiplicities. -/
theorem exclude_high {bs : List ℝ} {ρ A : ℝ} (hb : Admissible bs)
    (h4 : 4 < ρ) (hA : 0 < A)
    (h : Inequalities bs (fun w => w ^ (ρ : ℂ) * (A : ℂ)) 1) : False := by
  obtain ⟨w, hw, hn, he⟩ := high_angle h4
  have hd (b : ℝ) (hp : 0 < b) :
      difference ρ A w b 0 = 0 ∧ ∃ a, 0 < a ∧ Second (difference ρ A w b) a := by
    obtain ⟨heq, hlt⟩ := he b hp
    constructor
    · simp only [difference, ray, Complex.ofReal_zero, mul_zero, sub_zero, Complex.re_mul_ofReal]
      linear_combination A * heq
    · have hs := ray_second (z := b) hp ρ A
      have h₁ := ray_second (z := b * w) (by simpa using mul_pos hp hw) ρ A
      have h₂ := ray_second (z := b * star w) (by simpa using mul_pos hp hw) ρ A
      refine ⟨_, ?_, (h₁.add h₂).sub (hs.add hs)⟩
      have hpos : 0 < ρ * (ρ - 1) * A :=
        mul_pos (mul_pos (by linarith) (by linarith)) hA
      linarith only [mul_lt_mul_of_pos_left hlt hpos]
  obtain ⟨h0, a, _, ha, hs⟩ := sum_second hd bs hb.2
  apply hs.not_max (ha hb.1)
  apply Eventually.of_forall
  intro x
  change (bs.map (fun b => difference ρ A w b x)).sum ≤
    (bs.map (fun b => difference ρ A w b 0)).sum
  rw [h0, difference_eq, sub_nonpos]
  simpa only [hn, Complex.ofReal_one, mul_one, ray] using h.circle x w hw

end
end NeonLean.L3
