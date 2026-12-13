module

public import NeonLean.HeightComparison
public import NeonLean.MaxModulus

@[expose] public section

/-! A single dimensionless gap for a fixed list. All bounds using it are uniform in R. -/
namespace NeonLean.Recurrence

/-- The gap is selected from the fixed scales alone. Repeated copies of one are allowed. -/
structure Gap (bs : List ℝ) (d : ℝ) : Prop where
  pos : 0 < d
  small : d ≤ 1/8
  lower : ∀ b ∈ bs, 8*d ≤ b
  sep : ∀ b ∈ bs, b ≠ 1 → b ≤ 1-4*d

theorem gap_exists {bs : List ℝ} (hpos : ∀ b ∈ bs, 0 < b) (hle : ∀ b ∈ bs, b ≤ 1) :
    ∃ d : ℝ, Gap bs d := by
  induction bs with
  | nil => exact ⟨1/8, by constructor <;> norm_num⟩
  | cons b bs ih =>
    obtain ⟨d, hd⟩ := ih (fun a ha => hpos a (List.mem_cons_of_mem _ ha))
      (fun a ha => hle a (List.mem_cons_of_mem _ ha))
    have hp := hpos b (by simp)
    have hb := hle b (by simp)
    obtain ⟨e, he, hed, heb, hgap⟩ :
        ∃ e, 0 < e ∧ e ≤ d ∧ 8*e ≤ b ∧ (b ≠ 1 → b ≤ 1-4*e) := by
      by_cases h : b = 1
      · exact ⟨d, hd.pos, le_rfl, by linarith [hd.small], fun h' => (h' h).elim⟩
      · let e := min d (min (b/8) ((1-b)/4))
        have hh : b < 1 := lt_of_le_of_ne hb h
        have hm : e ≤ min (b/8) ((1-b)/4) := min_le_right _ _
        exact ⟨e, lt_min hd.pos (lt_min (by positivity) (by linarith)), min_le_left _ _,
          by linarith [hm.trans (min_le_left _ _)], fun _ => by linarith [hm.trans (min_le_right _ _)]⟩
    refine ⟨e, he, hed.trans hd.small, ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | h
      · exact heb
      · linarith [hd.lower a h]
    · intro a ha hne
      rcases List.mem_cons.mp ha with rfl | h
      · exact hgap hne
      · linarith [hd.sep a h hne]

variable {bs : List ℝ} {d : ℝ}

theorem Gap.inner_pos (h : Gap bs d) : 0 < 1 - 2*d := by linarith [h.small]
theorem Gap.outer_pos (h : Gap bs d) : 0 < 1 - d := by linarith [h.small]
theorem Gap.smaller (h : Gap bs d) (b : ℝ) (hb : b ∈ bs) (hne : b ≠ 1) :
    b ≤ 1 - 2*d := by linarith [h.sep b hb hne, h.pos]

/-- Exactly the data supplied by §2 after symmetrization, with no growth hypothesis. -/
structure EvenTest (bs : List ℝ) (f : ℂ → ℂ) : Prop where
  admissible : Admissible bs
  largest : (1 : ℝ) ∈ bs
  le_one : ∀ b ∈ bs, b ≤ 1
  entire : IsRealEntire f
  normalized : f 0 = 1
  even : Function.Even f
  test : TestNonneg bs 0 f

end NeonLean.Recurrence
