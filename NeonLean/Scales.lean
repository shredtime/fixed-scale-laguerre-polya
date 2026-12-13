module

public import NeonLean.Statement

@[expose] public section

/-!
# Fixed scales and their multiplicities

V5 (1.2) specifies a nonempty strictly increasing list, with a positive integer
multiplicity at each scale. This module compares that presentation to a list
with repetitions. It also compares the two statements, without asserting either.
The zero shifts remain separate throughout.
-/

namespace NeonLean

noncomputable section

/-- V5 parameters for the nonzero pairs. Only values of `mult` on `scales` are used. -/
structure GroupedScales where
  scales : List ℝ
  mult : ℝ → ℕ
  nonempty : scales ≠ []
  sorted : scales.SortedLT
  positive : ∀ b ∈ scales, 0 < b
  mult_pos : ∀ b ∈ scales, 0 < mult b

namespace GroupedScales

variable (s : GroupedScales)

/-- Repeat each magnitude once per conjugate root pair. -/
def expand : List ℝ := s.scales.flatMap (fun b => List.replicate (s.mult b) b)

theorem mem_expand {b : ℝ} : b ∈ s.expand ↔ b ∈ s.scales := by
  constructor
  · intro hb
    obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp hb
    exact (List.mem_replicate.mp h).2.symm ▸ ha
  · intro hb
    exact List.mem_flatMap.mpr ⟨b, hb, List.mem_replicate.mpr ⟨(s.mult_pos b hb).ne', rfl⟩⟩

theorem admissible : Admissible s.expand := by
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ s.nonempty
  exact ⟨List.ne_nil_of_mem (s.mem_expand.mpr hb), fun a ha => s.positive a (s.mem_expand.mp ha)⟩

theorem count_repeats (l : List ℝ) (k : ℝ → ℕ) (hl : l.Nodup) (b : ℝ) :
    (l.flatMap (fun a => List.replicate (k a) a)).count b =
      if b ∈ l then k b else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hl
    rw [List.flatMap_cons, List.count_append, ih hrest]
    by_cases h : b = a
    · subst b
      simp [ha]
    · simp [List.count_replicate, h, Ne.symm h]

theorem count_expand (b : ℝ) :
    s.expand.count b = if b ∈ s.scales then s.mult b else 0 :=
  count_repeats _ _ s.sorted.nodup b

/-- The distinction of two scales concerns the support, not the total degree. -/
theorem two_iff : HasTwoScales s.expand ↔ 1 < s.scales.length := by
  rw [← List.toFinset_card_of_nodup s.sorted.nodup, Finset.one_lt_card_iff]
  simp only [HasTwoScales, s.mem_expand, List.mem_toFinset]

/-- Sort the support and recover the multiplicities by counting in the original list. -/
def ofList (bs : List ℝ) (h : Admissible bs) : GroupedScales where
  scales := bs.toFinset.sort
  mult := fun b => bs.count b
  nonempty := by
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ h.1
    exact List.ne_nil_of_mem (a := b) (by simpa using hb)
  sorted := Finset.sortedLT_sort _
  positive := fun b hb => h.2 b (by simpa using hb)
  mult_pos := fun _ hb => List.count_pos_iff.mpr (by simpa using hb)

theorem expand_perm (bs : List ℝ) (h : Admissible bs) : (ofList bs h).expand.Perm bs := by
  apply List.perm_iff_count.mpr
  intro b
  rw [count_expand]
  simp only [ofList, Finset.mem_sort, List.mem_toFinset]
  split
  · rfl
  · exact (List.count_eq_zero_of_not_mem ‹b ∉ bs›).symm

/-- Regrouping recovers the original strictly increasing scales, in order. -/
theorem ofList_expand_scales : (ofList s.expand s.admissible).scales = s.scales := by
  change s.expand.toFinset.sort = s.scales
  have heq : s.expand.toFinset = s.scales.toFinset := by
    ext b
    simp only [List.mem_toFinset, s.mem_expand]
  rw [heq]
  exact (List.toFinset_sort (· ≤ ·) s.sorted.nodup).mpr s.sorted.sortedLE.pairwise

theorem ofList_expand_mult {b : ℝ} (hb : b ∈ s.scales) :
    (ofList s.expand s.admissible).mult b = s.mult b := by
  change s.expand.count b = s.mult b
  rw [s.count_expand, ite_eq_left hb]

/-- The identity works for test-polynomial factors and for shifted function values. -/
theorem prod_expand {M : Type*} [Monoid M] (g : ℝ → M) :
    (s.expand.map g).prod = (s.scales.map (fun b : ℝ => g b ^ s.mult b)).prod := by
  unfold expand
  induction s.scales with
  | nil => simp
  | cons b l ih =>
    rw [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate,
      List.prod_replicate, ih, List.map_cons, List.prod_cons]

/-- V5 (1.1) in grouped form with multiplicities as powers. -/
def product (r : ℕ) (f : ℂ → ℂ) (x : ℝ) (w : ℂ) : ℂ :=
  f (x : ℂ) ^ (2 * r) * (s.scales.map (fun b : ℝ =>
    (f ((x : ℂ) + Complex.I * (b : ℂ) * w) *
     f ((x : ℂ) - Complex.I * (b : ℂ) * w)) ^ s.mult b)).prod

theorem product_eq (r : ℕ) (f : ℂ → ℂ) (x : ℝ) :
    s.product r f x = shiftedProduct s.expand r f x := by
  funext w
  unfold product shiftedProduct
  rw [s.prod_expand]

/-- Each normalized derivative equals a nonnegative real number, as a complex number. -/
def test (r : ℕ) (f : ℂ → ℂ) : Prop :=
  ∀ (x : ℝ) (n : ℕ), ∃ a : ℝ, 0 ≤ a ∧
    iteratedDeriv (2 * n) (s.product r f x) (0 : ℂ) / (Nat.factorial (2 * n) : ℂ) = (a : ℂ)

theorem coeff_nonneg_iff (z : ℂ) :
    (∃ a : ℝ, 0 ≤ a ∧ z = (a : ℂ)) ↔ 0 ≤ z.re ∧ z.im = 0 := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨ha, rfl⟩
  · rintro ⟨hre, him⟩
    exact ⟨z.re, hre, Complex.ext rfl him⟩

theorem test_iff (r : ℕ) (f : ℂ → ℂ) : s.test r f ↔ TestNonneg s.expand r f := by
  simp only [test, TestNonneg, cardonCoeff, s.product_eq, coeff_nonneg_iff]

end GroupedScales

variable {bs cs : List ℝ}

theorem shiftedProduct_perm (h : bs.Perm cs) (r : ℕ) (f : ℂ → ℂ) (x : ℝ) :
    shiftedProduct bs r f x = shiftedProduct cs r f x := by
  funext w
  unfold shiftedProduct
  exact congrArg (fun t : ℂ => f (x : ℂ) ^ (2 * r) * t) (h.map _).prod_eq

theorem cardonCoeff_perm (h : bs.Perm cs) (r : ℕ) (f : ℂ → ℂ) (x : ℝ) (n : ℕ) :
    cardonCoeff bs r f x n = cardonCoeff cs r f x n := by
  unfold cardonCoeff
  rw [shiftedProduct_perm h]

theorem testNonneg_perm (h : bs.Perm cs) (r : ℕ) (f : ℂ → ℂ) :
    TestNonneg bs r f ↔ TestNonneg cs r f := by
  simp only [TestNonneg, cardonCoeff_perm h]

theorem hasTwoScales_perm (h : bs.Perm cs) : HasTwoScales bs ↔ HasTwoScales cs := by
  simp only [HasTwoScales, h.mem_iff]

/-- Explicit quantifier order: one fixed grouped test for all centers and orders. -/
theorem fixedScaleStatement_iff_grouped :
    FixedScaleStatement ↔
      ∀ (s : GroupedScales) (r : ℕ) (f : ℂ → ℂ), IsRealEntire f → (InLP f ↔ s.test r f) := by
  constructor
  · intro h s r f hf
    exact (h _ r f s.admissible hf).trans (s.test_iff r f).symm
  · intro h bs r f hb hf
    let s := GroupedScales.ofList bs hb
    exact ((h s r f hf).trans (s.test_iff r f)).trans
      (testNonneg_perm (GroupedScales.expand_perm bs hb) r f)

theorem mixedScaleForward_iff_grouped :
    MixedScaleForward ↔
      ∀ (s : GroupedScales) (r : ℕ) (f : ℂ → ℂ),
        1 < s.scales.length → IsRealEntire f → s.test r f → InLP f := by
  constructor
  · intro h s r f hs hf ht
    exact h _ r f s.admissible (s.two_iff.mpr hs) hf ((s.test_iff r f).mp ht)
  · intro h bs r f hb hm hf ht
    let s := GroupedScales.ofList bs hb
    have hp := GroupedScales.expand_perm bs hb
    exact h s r f (s.two_iff.mp ((hasTwoScales_perm hp).mpr hm)) hf
      ((s.test_iff r f).mpr ((testNonneg_perm hp r f).mpr ht))

end
end NeonLean
