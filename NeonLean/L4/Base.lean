module

public import NeonLean.L3

@[expose] public section

/-! A single exhaustion of the signed zeros, with exact multiplicities.
All centers use the same products. The logarithms are used only on their disks. -/
namespace NeonLean.L4
open Metric
noncomputable section

def Q (F : Finset ℝ) (m : ℝ → ℕ) (z : ℂ) : ℂ :=
  ∏ t ∈ F, (1 - z / (t : ℂ)) ^ (m t)

def rad (n : ℕ) : ℝ := (n : ℝ) + 1

structure Cutoff (f : ℂ → ℂ) where
  F : ℕ → Finset ℝ
  m : ℝ → ℕ
  K : ℕ → ℂ → ℂ
  g : ℕ → ℂ → ℂ
  mem : ∀ n t, t ∈ F n ↔ f t = 0 ∧ |t| ≤ rad n
  mult : ∀ t : ℝ, m t = (meromorphicOrderAt f (t : ℂ)).untop₀.toNat
  entire : ∀ n, Differentiable ℂ (K n)
  fac : ∀ n z, f z = Q (F n) m z * K n z
  holo : ∀ n, DifferentiableOn ℂ (g n) (ball 0 (rad n))
  norm : ∀ n, g n 0 = 0
  exp : ∀ n, ∀ z ∈ ball (0 : ℂ) (rad n), Complex.exp (g n z) = K n z

namespace Cutoff
variable {f : ℂ → ℂ} (a : Cutoff f)

def D (n : ℕ) (x : ℝ) : ℝ := (deriv (deriv (a.g n)) (x : ℂ)).re

def H (n : ℕ) (x : ℝ) (z : ℂ) : ℂ :=
  a.g n (↑x + z) + a.g n (↑x - z) - 2 * a.g n x

def invSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ t ∈ a.F n, (a.m t : ℝ) / (t - x) ^ 2

end Cutoff
end
end NeonLean.L4
