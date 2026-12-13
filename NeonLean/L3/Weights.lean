module

public import Mathlib

@[expose] public section

/-! Finite radial sums with a negligible right endpoint. -/
namespace NeonLean.L3

/-- The critical exponential rate on a fixed geometric grid.
The upper and lower tests leave the behavior at the rate itself open. -/
structure CriticalGrowth (X : ℕ → ℝ) (q : ℝ) : Prop where
  pos : ∀ k, 0 < X k
  rate : 0 < q
  upper : ∀ c : ℝ, q < c → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, X k ≤ C * c ^ k
  lower : ∀ c : ℝ, 0 < c → c < q → ∀ C : ℝ, 0 < C → ∃ k : ℕ, C * c ^ k < X k

/-- Discount just below the critical rate. No choice about convergence at
the critical rate is needed. The first summand can be made negligible by
choosing the mass target large, while the first omitted summand costs at
most a fraction `δ` of the mass. -/
theorem CriticalGrowth.cut {X : ℕ → ℝ} {q : ℝ} (h : CriticalGrowth X q)
    {p δ B : ℝ} (hp : 0 < p) (hpq : p < q) (hd : 0 < δ)
    (hq : q < p * (1 + δ)) (hB : 0 < B) :
    ∃ n : ℕ, B ≤ ∑ k ∈ Finset.range n, X k / p ^ k ∧
      X n / p ^ n ≤ δ * ∑ k ∈ Finset.range n, X k / p ^ k := by
  let S (n : ℕ) := ∑ k ∈ Finset.range n, X k / p ^ k
  have hs (n : ℕ) : S (n + 1) = S n + X n / p ^ n := Finset.sum_range_succ _ _
  have hnn (n : ℕ) : 0 ≤ S n :=
    Finset.sum_nonneg (fun k _ => (div_pos (h.pos k) (pow_pos hp k)).le)
  -- A single large discounted point forces the mass above B.
  obtain ⟨k, hk⟩ := h.lower p hp hpq B hB
  let m := k + 1
  have hm : B ≤ S m := by
    rw [show m = k + 1 from rfl, hs]
    exact ((lt_div_iff₀ (pow_pos hp k)).mpr hk).le.trans (le_add_of_nonneg_left (hnn k))
  change ∃ n : ℕ, B ≤ S n ∧ X n / p ^ n ≤ δ * S n
  by_contra! hfail
  -- If there is never a good cut, the mass grows geometrically.
  have grow (j : ℕ) : B * (1 + δ) ^ j ≤ S (m + j) := by
    induction j with
    | zero => simpa only [pow_zero, mul_one, add_zero] using hm
    | succ j ih =>
      have hb : B ≤ S (m + j) :=
        (le_mul_of_one_le_right hB.le (one_le_pow₀ (by linarith only [hd] : 1 ≤ 1 + δ))).trans ih
      rw [pow_succ, ← mul_assoc, ← Nat.add_assoc, hs]
      exact (mul_le_mul_of_nonneg_right ih (by positivity)).trans
        (by linarith only [hfail (m + j) hb])
  -- This would force each omitted term to beat a supercritical bound.
  obtain ⟨c, hqc, hc⟩ := exists_between hq
  obtain ⟨C, hC, hupper⟩ := h.upper c hqc
  have hc0 : 0 < c := h.rate.trans hqc
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one
    (show 0 < δ * B * p ^ m / (C * c ^ m) by positivity)
    ((div_lt_one (by positivity : 0 < p * (1 + δ))).mpr hc)
  rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)] at hj
  have hb : B ≤ S (m + j) :=
    (le_mul_of_one_le_right hB.le (one_le_pow₀ (by linarith only [hd] : 1 ≤ 1 + δ))).trans (grow j)
  have hpoint := (lt_div_iff₀ (pow_pos hp (m + j))).mp (hfail (m + j) hb)
  apply (hupper (m + j)).not_gt
  calc C * c ^ (m + j) = c ^ j * (C * c ^ m) := by rw [pow_add]; ring
    _ < δ * B * p ^ m * (p * (1 + δ)) ^ j := hj
    _ = δ * (B * (1 + δ) ^ j) * p ^ (m + j) := by rw [pow_add, mul_pow]; ring
    _ ≤ δ * S (m + j) * p ^ (m + j) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (grow j) hd.le) (by positivity)
    _ < X (m + j) := hpoint

open Filter
open scoped Topology

/-- Choose finite windows whose mass diverges and whose right endpoints
vanish after normalization. In particular the two endpoint errors can be
controlled along one sequence at every point of the model. -/
theorem CriticalGrowth.windows {X : ℕ → ℝ} {q : ℝ} (h : CriticalGrowth X q) :
    ∃ (p : ℕ → ℝ) (N : ℕ → ℕ), (∀ i, 0 < p i) ∧ Tendsto p atTop (𝓝 q) ∧
      (∀ i, 0 < ∑ k ∈ Finset.range (N i), X k / (p i) ^ k) ∧
      Tendsto (fun i => ∑ k ∈ Finset.range (N i), X k / (p i) ^ k) atTop atTop ∧
      Tendsto (fun i => (X (N i) / (p i) ^ (N i)) /
        (∑ k ∈ Finset.range (N i), X k / (p i) ^ k)) atTop (𝓝 0) := by
  let ε (i : ℕ) := 1 / ((i : ℝ) + 1)
  let p (i : ℕ) := q / (1 + ε i)
  have he (i) : 0 < ε i := by unfold ε; positivity
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (i) : 0 < p i := div_pos h.rate (add_pos one_pos (he i))
  have hpq (i) : p i < q := div_lt_self h.rate (lt_add_of_pos_right _ (he i))
  have hd (i) : q < p i * (1 + (ε i + ε i)) := by
    calc q = p i * (1 + ε i) :=
            (div_mul_cancel₀ q (add_pos one_pos (he i)).ne').symm
      _ < p i * (1 + (ε i + ε i)) :=
            mul_lt_mul_of_pos_left (add_lt_add_right (lt_add_of_pos_right _ (he i)) _) (hp i)
  choose N hN hlast using fun i => h.cut (hp i) (hpq i) (add_pos (he i) (he i)) (hd i)
    (show 0 < (i : ℝ) + 1 by positivity)
  have hS (i) : 0 < ∑ k ∈ Finset.range (N i), X k / (p i) ^ k :=
    (show 0 < (i : ℝ) + 1 by positivity).trans_le (hN i)
  refine ⟨p, N, hp, ?_, hS, ?_, ?_⟩
  · have hden : Tendsto (fun i => 1 + ε i) atTop (𝓝 1) := by
      simpa only [add_zero] using ht.const_add 1
    simpa only [div_one, Pi.div_def, p] using
      (tendsto_const_nhds (x := q)).div hden one_ne_zero
  · exact tendsto_atTop_mono
      (fun i => (le_add_of_nonneg_right zero_le_one).trans (hN i)) tendsto_natCast_atTop_atTop
  · have hlim : Tendsto (fun i => ε i + ε i) atTop (𝓝 0) := by
      simpa only [add_zero] using ht.add ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun i => (div_pos (div_pos (h.pos _) (pow_pos (hp i) _)) (hS i)).le)
      (fun i => (div_le_iff₀ (hS i)).mpr (hlast i))

end NeonLean.L3
