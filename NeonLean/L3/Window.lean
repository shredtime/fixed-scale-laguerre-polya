module

public import Mathlib

@[expose] public section

/-! A finite positive sum, including its full complex endpoint identity.
The denominator is the sum of the masses with exactly the same weights. -/
namespace NeonLean.L3
open Filter
open scoped Topology
noncomputable section

/-- Keep the individual functions jointly with their normalization. -/
inductive Blend (F : ℕ → ℂ → ℂ) (X : ℕ → ℝ) : (ℂ → ℂ) → ℝ → Prop
  | term (k : ℕ) : Blend F X (F k) (X k)
  | zero : Blend F X 0 0
  | add {f g : ℂ → ℂ} {m n : ℝ} :
      Blend F X f m → Blend F X g n → Blend F X (f + g) (m + n)
  | scale {f : ℂ → ℂ} {m c : ℝ} : 0 ≤ c → Blend F X f m → Blend F X (c • f) (c * m)

variable {X : ℕ → ℝ} {F : ℕ → ℂ → ℂ}

theorem Blend.norm_le {f : ℂ → ℂ} {m : ℝ} (h : Blend F X f m)
    {z : ℂ} {C : ℝ} (hb : ∀ k, ‖F k z‖ ≤ C * X k) : ‖f z‖ ≤ C * m := by
  induction h with
  | term k => exact hb k
  | zero => simp
  | add _ _ ih jh =>
    rw [Pi.add_apply, mul_add]
    exact (norm_add_le _ _).trans (add_le_add ih jh)
  | @scale f m c hc _ ih =>
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left ih hc

def window (F : ℕ → ℂ → ℂ) (p : ℝ) (n : ℕ) (s : ℝ) : ℂ → ℂ :=
  s⁻¹ • ∑ k ∈ Finset.range n, (p ^ k)⁻¹ • F k

theorem window_blend {p : ℝ} (hp : 0 < p) (n : ℕ) {s : ℝ} (hs : 0 < s)
    (he : s = ∑ k ∈ Finset.range n, X k / p ^ k) :
    Blend F X (window F p n s) 1 := by
  have h (k : ℕ) : Blend F X (∑ i ∈ Finset.range k, (p ^ i)⁻¹ • F i)
      (∑ i ∈ Finset.range k, X i / p ^ i) := by
    induction k with
    | zero => simpa using (Blend.zero (F := F) (X := X))
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, div_eq_inv_mul]
      exact ih.add (.scale (by positivity) (.term k))
  have hm := (h n).scale (inv_pos.mpr hs).le
  rw [← he, inv_mul_cancel₀ hs.ne'] at hm
  exact hm

theorem window_endpoint {d p : ℝ} (hp : 0 < p) (n : ℕ) (s : ℝ) (z : ℂ)
    (h : ∀ k, F k (d * z) = F (k + 1) z) :
    window F p n s (d * z) - (p : ℂ) * window F p n s z =
      (p : ℂ) * ((F n z / (p : ℂ) ^ n - F 0 z) / (s : ℂ)) := by
  let a (k : ℕ) := F k z / (p : ℂ) ^ k
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have he (k : ℕ) : ((p : ℂ) ^ k)⁻¹ * F k (d * z) = p * a (k + 1) := by
    dsimp [a]
    rw [h, pow_succ]
    field_simp
  simp only [window, Pi.smul_apply, Finset.sum_apply, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_pow, he, ← Finset.mul_sum]
  have ht := Finset.sum_range_sub a n
  rw [Finset.sum_sub_distrib] at ht
  simp only [a, pow_zero, inv_one, div_eq_inv_mul] at ht ⊢
  rw [sub_eq_iff_eq_add.mp ht]
  ring

/-- At a fixed point the entire error tends to zero. The first omitted
term and the initial term are controlled separately. -/
theorem endpoint_vanish {q d C : ℝ} {z : ℂ} {p S : ℕ → ℝ} {N : ℕ → ℕ}
    (hp : ∀ i, 0 < p i) (hpq : Tendsto p atTop (𝓝 q))
    (hs : ∀ i, 0 < S i) (hsInf : Tendsto S atTop atTop)
    (ht : Tendsto (fun i => (X (N i) / p i ^ N i) / S i) atTop (𝓝 0))
    (hb : ∀ k, ‖F k z‖ ≤ C * X k) (he : ∀ k, F k (d * z) = F (k + 1) z) :
    Tendsto (fun i => window F (p i) (N i) (S i) (d * z) -
      (p i : ℂ) * window F (p i) (N i) (S i) z) atTop (𝓝 0) := by
  have hlast : Tendsto (fun i => F (N i) z / (p i : ℂ) ^ N i / (S i : ℂ)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun i => C * ((X (N i) / p i ^ N i) / S i))
    · intro i
      rw [norm_div, norm_div, norm_pow, Complex.norm_of_nonneg (hp i).le,
        Complex.norm_of_nonneg (hs i).le, ← mul_div_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (hb _) (pow_pos (hp i) _).le) (hs i).le
    · simpa using ht.const_mul C
  have hi : Tendsto (fun i => F 0 z / (S i : ℂ)) atTop (𝓝 0) := by
    simp only [div_eq_mul_inv, ← Complex.ofReal_inv]
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero.comp hsInf)).const_mul (F 0 z)
  simp_rw [window_endpoint (hp _) _ _ _ he, sub_div]
  simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hpq).mul (hlast.sub hi)

end
end NeonLean.L3
