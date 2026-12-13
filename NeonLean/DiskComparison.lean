module

public import NeonLean.ComparisonCircle
public import NeonLean.DilationInverse
public import NeonLean.DiskMajorant
public import NeonLean.MeanControl
public import NeonLean.ScaleMeans
public import NeonLean.SchwarzMean
public import NeonLean.MaxModulus

@[expose] public section

/-! Reverse growth estimate at a single radius. No global growth, real-zero,
evenness or coefficient hypothesis enters the analytic inversion. -/
namespace NeonLean.Comparison
open Metric

/-- Recover the real part of the majorant on the smaller disk. Subtracting
the full complex center value eliminates any arbitrary imaginary constant. -/
theorem recover_majorant {bs : List ℝ} (hp : ∀ b ∈ bs, 0 < b)
    (hle : ∀ b ∈ bs, b ≤ 1) (htop : 1 ∈ bs)
    {R s E : ℝ} (hR : 0 < R) (hs : 3*R/2 < s) (hE : 0 ≤ E)
    {h : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h (closedBall 0 s))
    (hcenter : (h 0).re ≤ E)
    (hmean : Real.circleAverage (fun w => |(scaleSum bs h w).re|) 0 s ≤
      ((bs.length : ℝ)+2)*E)
    {z : ℂ} (hz : ‖z‖ ≤ R) :
    (h z).re ≤ (1+60*((bs.length : ℝ)+2))*E := by
  let M := 12 * (((bs.length : ℝ)+2)*E)
  have hM : 0 ≤ M := by unfold M; positivity
  have ha : AnalyticOnNhd ℂ (fun w => h w - h 0) (closedBall 0 (5*R/4)) :=
    (hh.mono (closedBall_subset_closedBall (by linarith))).sub analyticOnNhd_const
  have hG := scaleSum_analytic hp hle hh
  have hb : ∀ w ∈ sphere (0 : ℂ) (5*R/4),
      ‖(bs.map (fun b : ℝ => h ((b : ℂ) * w) - h 0)).sum‖ ≤ M := by
    intro w hw
    rw [scaleSum_sub_zero]
    exact (schwarz_mean hR hs hG (mem_sphere_zero_iff_norm.mp hw).le).trans
      (mul_le_mul_of_nonneg_left hmean (by norm_num))
  have hh' := dilation_inverse hp hle htop hR hM ha hb hz
  have hu := (Complex.re_le_norm (h z - h 0)).trans hh'
  rw [Complex.sub_re] at hu
  unfold M at hu
  linarith only [hu, hcenter]

/-- The only estimate assumed is the bound for the finite sum at nonzeros
at this one scale. In particular this lemma applies even if E = 0. -/
theorem of_scaleLog_bound {bs : List ℝ} (hp : ∀ b ∈ bs, 0 < b)
    (hle : ∀ b ∈ bs, b ≤ 1) (htop : 1 ∈ bs)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 = 1)
    {R E : ℝ} (hR : 0 < R) (hE : 0 ≤ E)
    (hub : ∀ z : ℂ, ‖z‖ ≤ 2*R → (∀ b ∈ bs, f ((b : ℂ) * z) ≠ 0) →
      scaleLog bs f z ≤ E) :
    maxLog f R ≤ (1+60*((bs.length : ℝ)+2))*E := by
  obtain ⟨s, hl, hu, hn⟩ := comparison_circle (bs := bs) hf h0 hR
  have hs : 0 < s := by linarith
  have hnf : ∀ z ∈ sphere (0 : ℂ) s, f z ≠ 0 := by
    intro z hz
    simpa only [Complex.ofReal_one, one_mul] using hn z hz 1 htop
  obtain ⟨h, hh, hmajor, heq⟩ := disk_majorant hf h0 hs hnf
  obtain ⟨cs, hsplit⟩ := scaleLog_split htop f
  obtain ⟨hv, hv0⟩ := scaleLog_mean bs hf h0 hs
  obtain ⟨hw, hw0⟩ := scaleLog_mean cs hf h0 hs
  have hu' : ∀ z ∈ sphere (0 : ℂ) s, scaleLog bs f z ≤ E :=
    fun z hz => hub z ((mem_sphere_zero_iff_norm.mp hz).le.trans hu.le) (hn z hz)
  have hG := scaleSum_analytic hp hle hh
  have hgt : ∀ z ∈ sphere (0 : ℂ) s, scaleLog bs f z ≤ (scaleSum bs h z).re :=
    fun z hz => scaleLog_le_scaleSum hp hle hmajor (sphere_subset_closedBall hz) (hn z hz)
  have hrest : ∀ z ∈ sphere (0 : ℂ) s, (h z).re + scaleLog cs f z = scaleLog bs f z := by
    intro z hz
    rw [← heq z hz, hsplit]
  obtain ⟨hcenter, hmean⟩ := mean_control hs hv hw hv0 hw0 hu' hG hh hgt hrest
    (scaleSum_zero bs h) (Nat.cast_nonneg _)
  apply maxLog_le hf h0 hR
  intro z hz hfz
  exact (hmajor z (mem_closedBall_zero_iff.mpr (hz.trans (by linarith))) hfz).trans
    (recover_majorant hp hle htop hR hl hE hh hcenter hmean hz)

end NeonLean.Comparison
