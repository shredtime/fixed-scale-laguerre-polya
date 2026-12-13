module

public import NeonLean.L4.Basic
public import NeonLean.L4.Curvature
public import NeonLean.L4.Pair
public import NeonLean.L4.Remainder

@[expose] public section

/-! Discharge the fourth-order hypothesis at each eligible center separately.
The sign argument needs the function error. The two reflections need its
second derivative. Both limits use a single exhaustion of the original f. -/
namespace NeonLean.L4.Cutoff
open Filter Metric Recurrence
open scoped Topology
noncomputable section

variable {bs : List ℝ} {f : ℂ → ℂ} (a : Cutoff f)

theorem second_at_center (hf : IsRealEntire f) {x : ℝ} (hx : f x ≠ 0)
    {n : ℕ} (hr : |x| < rad n / 2) :
    deriv (deriv (a.H n x)) 0 = 2 * (a.D n x : ℂ) := by
  have he : (a.D n x : ℂ) = deriv (deriv (a.g n)) (x : ℂ) :=
    Complex.ext rfl (a.real_second hf n x hx (hr.trans (half_lt_self (rad_pos n)))).symm
  rw [a.H_second hr (mem_ball_self (half_pos (rad_pos n))), add_zero, sub_zero, he, two_mul]

theorem tails (hf : IsRealEntire f) (h0 : f 0 = 1) (x : ℝ) (hx : f x ≠ 0)
    (hp : EvenTest bs (normalizedPair f x)) :
    TendstoLocallyUniformlyOn (fun n z => a.H n x z - (a.D n x : ℂ) * z ^ 2)
      (fun _ => 0) atTop Set.univ ∧
    ∀ y : ℝ, Tendsto (fun n => a.D n (x + y) + a.D n (x - y) - 2 * a.D n x)
      atTop (𝓝 0) := by
  let M n := maxLog (normalizedPair f x) (3 * rad n)
  have hm : Tendsto (fun n => M n / rad n ^ 4) atTop (𝓝 0) := by
    have hu := hp.fourth_vanishes.comp
      (rad_top.const_mul_atTop (show (0 : ℝ) < 3 by norm_num))
    have hh := hu.mul_const ((3 : ℝ) ^ 4)
    rw [zero_mul] at hh
    refine hh.congr (fun n => ?_)
    change M n / (3 * rad n) ^ 4 * 3 ^ 4 = M n / rad n ^ 4
    rw [mul_pow]
    field_simp [ne_of_gt (rad_pos n)]
  have hx' : ∀ᶠ n in atTop, |x| < rad n / 2 := half_top.eventually (eventually_gt_atTop _)
  obtain ⟨he, hd⟩ := even_remainder (H := fun n => a.H n x) hm (by
    filter_upwards [hx'] with n hn
    exact ⟨a.H_holo hn, a.H_zero n x, a.H_even n x, a.pair_bound hf h0 n x hx hn⟩)
  constructor
  · apply he.congr_inseparable
    filter_upwards [hx'] with n hn
    intro z _
    apply Inseparable.of_eq
    rw [a.second_at_center hf hx hn, mul_div_cancel_left₀ _ two_ne_zero]
  · intro y
    have hlim : Tendsto (fun n => (deriv (deriv (a.H n x)) (y : ℂ) -
        deriv (deriv (a.H n x)) 0).re) atTop (𝓝 0) :=
      Complex.continuous_re.continuousAt.tendsto.comp (hd (y : ℂ))
    refine hlim.congr' ?_
    filter_upwards [hx', half_top.eventually (eventually_gt_atTop ‖(y : ℂ)‖)] with n hn hy
    rw [a.H_second hn (mem_ball_zero_iff.mpr hy), a.second_at_center hf hx hn]
    simp only [D, Complex.ofReal_add, Complex.ofReal_sub, Complex.add_re, Complex.sub_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, mul_zero, sub_zero]

end
end NeonLean.L4.Cutoff
