# Theorem 1.1 in Lean

Import `NeonLean.L4`. The final declaration in [Characterization.lean](NeonLean/L4/Characterization.lean) is in the namespace `NeonLean`.

```lean
theorem characterization (s : GroupedScales) (r : ℕ) (c : ℝ) (hc : 0 < c)
    (f : ℂ → ℂ) (hf : IsRealEntire f) :
    (∃ p : ℕ → Polynomial ℝ, (∀ n, IsRealRooted (p n)) ∧
      TendstoLocallyUniformly (fun n => evalComplex (p n)) f atTop) ↔
    PolynomialTestNonneg (s.polynomial r c) f :=
  manuscript_characterization s r c hc f hf
```

The auxiliary polynomial in [the paper](paper.pdf) is `s.polynomial r c`. The bound variable `p` on the left names the **sequence of approximating polynomials**. The two play different roles.

## Reading the quantifiers

| Mathematical condition | Where to check it |
|---|---|
| One fixed polynomial with at least one positive magnitude | [GroupedScales](NeonLean/Scales.lean) requires a nonempty, strictly increasing list of positive reals. Its natural multiplicity function is positive on that list. Only values on the list enter the product. Both single and mixed magnitudes are allowed. |
| Exact exponents and leading factor | [GroupedScales.polynomial](NeonLean/Correspondence.lean) forms $c X^{2r}\prod_j(X^2+b_j^2)^{k_j}$ with $c>0$ and $r\ge 0$. [PolynomialBridge.lean](NeonLean/PolynomialBridge.lean) identifies the multiset of actual complex roots. Each sign of $ib_j$ occurs $k_j$ times and zero occurs $2r$ times. The scalar contributes no root. |
| Every real entire input | [IsRealEntire](NeonLean/Statement.lean) requires complex differentiability everywhere and zero imaginary part at every real argument. The theorem imposes no bound on order or type and no condition on zeros, sign or normalization. |
| Every real center and every index | [PolynomialTestNonneg](NeonLean/PolynomialBridge.lean) takes each real $x$ and each natural $n$, including zero. The coefficient must equal a nonnegative real number in $\mathbb C$. The witness may depend on $x,n$, while the polynomial stays fixed. |
| Taylor coefficient | `rootProduct` multiplies $f(x+\xi w)$ over the root multiset. `rootCoeff` differentiates in the complex variable $w$ at zero to order $2n$ and divides by $(2n)!$. [Taylor.lean](NeonLean/Taylor.lean) treats the even expansion and reality of the coefficients. |
| Laguerre–Pólya membership | [IsRealRooted](NeonLean/Statement.lean) requires a nonzero real polynomial whose **complex** zeros are real. [Approximation.lean](NeonLean/Approximation.lean) proves equivalence between approximation on disks and one ordinary sequence converging uniformly on every compact set. Nonzero constants tending to zero include the zero function. |

[Indexed.lean](Indexed.lean) spells out the statement with a finite tuple of scales, a positive integer multiplicity at each index, the polynomial equality, and uniform convergence on each compact set. Its complex order requires zero imaginary part and nonnegative real part. This checks the translation by applying the same proof.

## Following the two implications

1. **Membership implies the inequalities.** [Necessity.lean](NeonLean/Necessity.lean) combines real-rooted polynomial factorization with convergence of the shifted products and their derivatives.
2. **The inequalities imply membership.** [ScaleReduction.lean](NeonLean/ScaleReduction.lean) obtains a mixed list from the one given test by multiplying its generating function at $w$ and $2w$. [ZeroFactor.lean](NeonLean/ZeroFactor.lean) removes the factor $f(x)^{2r}$ by continuity at real zeros. When $r=0$ this factor is one everywhere. [Reduction.lean](NeonLean/Reduction.lean) handles the zero function separately, derives reality of the zeros and uses a reversible normalization.
3. **Growth and recovery in the converse.** Sections 3–6 use [disk estimates](NeonLean/Recurrence.lean), [growth comparison](NeonLean/GrowthComparison.lean), [geometric grids](NeonLean/L3/Homogenize.lean) and [angular inequalities](NeonLean/L3/Order.lean) to bound the order of the normalized even pairs. Sections 7–8 use [finite removal of real zeros](NeonLean/L4/Extract.lean), a [curvature bound](NeonLean/L4/Prefix.lean) and [two reflections](NeonLean/L4/Reflection.lean) to [recover the original function](NeonLean/L4/Limit.lean). An ultrafilter is used internally. [Closure on disks](NeonLean/L4/LPClosure.lean) suffices for the ordinary polynomial sequence in the conclusion.

The full subharmonic model in [Model.lean](NeonLean/L3/Model.lean) and the ordinary convergence of the explicit cutoffs in [L4Sequence.lean](L4Sequence.lean) give supplementary results. The main theorem uses the analytic inequalities and the weaker convergence described above.

Some source comments record earlier stages of this proof. References to V5 concern an earlier exposition, and a reference to a reviewer note records the origin of a disk argument. The reduction modules pose an intermediate implication that `normalized_mixed_forward` later proves. The formal proof is self-contained relative to the pinned dependencies. Kernel checking addresses Lean terms. The correspondence with mathematical intent, the written arguments and the historical claims require separate review.
