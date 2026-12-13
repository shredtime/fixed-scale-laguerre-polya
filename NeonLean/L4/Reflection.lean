module

public import NeonLean.L4.Base

@[expose] public section

/-! Two reflections determine the limiting logarithmic curvature. The
reflected evaluation points can lie on zeros. Only the centers have to be
eligible. In particular no zero-free arithmetic progression is required. -/
namespace NeonLean.L4
open Filter
open scoped Topology

/-- An eventually nonpositive family cannot acquire a strictly positive
translation increment at every fixed location. No uniformity in y is used. -/
private theorem step_nonpos {D : ℕ → ℝ → ℝ} {c s b : ℝ}
    (hD : ∀ y, ∀ᶠ n in atTop, D n y ≤ 0)
    (h0 : Tendsto (fun n => D n 0) atTop (𝓝 c))
    (hs : ∀ y, Tendsto (fun n => D n (y + s) - D n y) atTop (𝓝 b)) : b ≤ 0 := by
  have ht (k : ℕ) : Tendsto (fun n => D n (k * s)) atTop (𝓝 (c + k * b)) := by
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have hu := (hs (k * s)).add ih
      simp only [sub_add_cancel] at hu
      simpa only [Nat.cast_succ, add_mul, one_mul, ← add_assoc, add_comm b] using hu
  by_contra! hb
  obtain ⟨k, hk⟩ := exists_nat_gt (-c / b)
  have hle := le_of_tendsto (ht k) (hD _)
  linarith only [(div_lt_iff₀ hb).mp hk, hle]

theorem two_reflections {D : ℕ → ℝ → ℝ} {x c d : ℝ}
    (hD : ∀ y, ∀ᶠ n in atTop, D n y ≤ 0)
    (h0 : Tendsto (fun n => D n 0) atTop (𝓝 c))
    (hx : Tendsto (fun n => D n x) atTop (𝓝 d))
    (hr0 : ∀ y, Tendsto (fun n => D n (0 + y) + D n (0 - y) - 2 * D n 0) atTop (𝓝 0))
    (hrx : ∀ y, Tendsto (fun n => D n (x + y) + D n (x - y) - 2 * D n x) atTop (𝓝 0)) :
    d = c := by
  have hs (y) : Tendsto (fun n => D n (y + 2*x) - D n y) atTop (𝓝 (2*(d-c))) := by
    have h := ((hrx (y+x)).sub (hr0 y)).add ((hx.sub h0).const_mul 2)
    simp only [sub_zero, zero_add] at h
    apply h.congr
    intro n
    rw [show x + (y+x) = y + 2*x by ring, show x - (y+x) = 0-y by ring]
    ring
  have hu := step_nonpos hD h0 hs
  have hs' (y) : Tendsto (fun n => D n (y + -(2*x)) - D n y) atTop (𝓝 (-(2*(d-c)))) := by
    simpa only [neg_sub, neg_add_cancel_right] using (hs (y + -(2*x))).neg
  have hl := step_nonpos hD h0 hs'
  linarith only [hl, hu]

end NeonLean.L4
