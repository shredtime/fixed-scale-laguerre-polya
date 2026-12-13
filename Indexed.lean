import NeonLean.L4

/-! A separate statement probe with a finite index type, the actual
polynomial as a parameter, compact-uniform convergence and the complex
partial order. Both sides of the equivalence use only Mathlib concepts. -/

namespace L5Indexed

open Polynomial Filter
open scoped ComplexOrder

theorem indexed (m : ℕ) (hm : 0 < m) (b : Fin m → ℝ)
    (hb : StrictMono b) (hpos : ∀ j, 0 < b j)
    (k : Fin m → ℕ) (hk : ∀ j, 0 < k j)
    (r : ℕ) (c : ℝ) (hc : 0 < c)
    (P : Polynomial ℝ)
    (hP : P = C c * X ^ (2 * r) * ∏ j : Fin m, (X ^ 2 + C (b j ^ 2)) ^ k j)
    (f : ℂ → ℂ) (hd : Differentiable ℂ f) (hr : ∀ x : ℝ, (f ↑x).im = 0) :
    (∃ q : ℕ → Polynomial ℝ,
      (∀ n, q n ≠ 0 ∧ ∀ z : ℂ, (q n).eval₂ (algebraMap ℝ ℂ) z = 0 → z.im = 0) ∧
      ∀ K : Set ℂ, IsCompact K →
        TendstoUniformlyOn (fun n z => (q n).eval₂ (algebraMap ℝ ℂ) z) f atTop K) ↔
    ∀ (x : ℝ) (n : ℕ),
      0 ≤ iteratedDeriv (2 * n)
        (fun w : ℂ => ((P.aroots ℂ).map (fun ξ => f (↑x + ξ * w))).prod) (0 : ℂ) /
          (Nat.factorial (2 * n) : ℂ) := by
  let s : NeonLean.GroupedScales :=
    { scales := List.ofFn b
      mult := Function.extend b k (fun _ => 0)
      nonempty := List.ne_nil_of_length_pos (by simpa using hm)
      sorted := hb.sortedLT_ofFn
      positive := by
        intro x hx
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
        exact hpos j
      mult_pos := by
        intro x hx
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
        rw [hb.injective.extend_apply]
        exact hk j }
  have he : s.polynomial r c = P := by
    rw [hP]
    simp only [NeonLean.GroupedScales.polynomial, s, List.map_ofFn, List.prod_ofFn,
      Function.comp_apply, hb.injective.extend_apply]
  have h := NeonLean.characterization s r c hc f ⟨hd, hr⟩
  rw [he] at h
  refine Iff.trans ?_ (h.trans ?_)
  · refine exists_congr fun q => and_congr Iff.rfl ?_
    exact tendstoLocallyUniformly_iff_forall_isCompact.symm
  · unfold NeonLean.PolynomialTestNonneg
    refine forall_congr' fun x => forall_congr' fun n => ?_
    rw [Complex.nonneg_iff]
    constructor
    · rintro ⟨a, ha, ha'⟩
      change 0 ≤ (NeonLean.rootCoeff P f x n).re ∧ 0 = (NeonLean.rootCoeff P f x n).im
      rw [ha']
      exact ⟨ha, rfl⟩
    · rintro ⟨hre, him⟩
      exact ⟨_, hre, Complex.ext rfl him.symm⟩

#check indexed
#print axioms indexed

end L5Indexed
