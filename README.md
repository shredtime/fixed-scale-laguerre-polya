# A fixed mixed-scale criterion for the Laguerre–Pólya class

**Tyler Mills** · Formally verified mathematical preprint · v1.0.2 · 24 December 2026

[![DOI 10.5281/zenodo.25589730](https://zenodo.org/badge/DOI/10.5281/zenodo.25589730.svg)](https://doi.org/10.5281/zenodo.25589730)

For a real entire function, **one fixed polynomial** of the form below suffices to test membership in the Laguerre–Pólya class. The criterion uses all even Taylor coefficients at all real centers and assumes no bound on the order of growth.

[Read the paper](paper.pdf) · [Find the Lean theorem](NeonLean/L4/Characterization.lean) · [Check the definitions](FORMALIZATION.md) · [Reproduce the verification](VERIFICATION.md)

## Theorem 1.1

Fix integers $m\ge 1$, $k_1,\ldots,k_m\ge 1$ and $r\ge 0$, positive real scales $0<b_1<\cdots<b_m$ and a real $c_0>0$. Write

$$
p(X)=c_0 X^{2r}\prod_{j=1}^m (X^2+b_j^2)^{k_j}.
$$

Let $f$ be entire on $\mathbb C$ and real on $\mathbb R$. Count every complex root of $p$ with its multiplicity and form

$$
F_p(f;x,w)=\prod_{\xi\in\mathrm{Roots}(p)}f(x+\xi w).
$$

Then $f$ belongs to the Laguerre–Pólya class **if and only if**, for each $x\in\mathbb R$ and each integer $n\ge 0$,

$$
[w^{2n}]F_p(f;x,w)
=\frac{1}{(2n)!}\left.\frac{d^{2n}}{dw^{2n}}F_p(f;x,w)\right|_{w=0}
\in [0,\infty).
$$

Membership means that a single sequence of nonzero real polynomials with only real zeros converges to $f$ uniformly on every compact subset of $\mathbb C$. This includes the zero function by approximation with constants. The zero roots of $p$ supply the factor $f(x)^{2r}$, interpreted as one when $r=0$.

## The theorem in Lean

In Lean 4.36.0, `#check NeonLean.characterization` prints this type for the [exported declaration](NeonLean/L4/Characterization.lean#L78).

```lean
NeonLean.characterization (s : NeonLean.GroupedScales) (r : ℕ) (c : ℝ) (hc : 0 < c) (f : ℂ → ℂ)
  (hf : NeonLean.IsRealEntire f) :
  (∃ p,
      (∀ (n : ℕ), NeonLean.IsRealRooted (p n)) ∧
        TendstoLocallyUniformly (fun n => NeonLean.evalComplex (p n)) f Filter.atTop) ↔
    NeonLean.PolynomialTestNonneg (s.polynomial r c) f
```

Here `s` groups the positive scales with their multiplicities. The left side expresses locally uniform approximation by real-rooted polynomials. The right side tests the coefficients for the one polynomial determined by `s`, `r` and `c`. See the [definitions and correspondence with Theorem 1.1](FORMALIZATION.md).

After building `NeonLean.L4`, run `lake env lean Check.lean` to reproduce the signature and the following axiom check in [Check.lean](Check.lean).

```lean
#print axioms NeonLean.characterization
```

Lean reports exactly `propext`, `Classical.choice` and `Quot.sound`. The [verification guide](VERIFICATION.md) gives the pinned environment, kernel replay commands and output.

## Why the mixed case matters

With two scales, for example $1$ and $2$, a single test controls the coefficients of the product of the pair at $w$ and the pair at $2w$. Coefficientwise nonnegativity of a product alone generally gives no such conclusion for its factors. The converse uses the common test at all real centers to recover the required approximation. Only the prescribed polynomial is tested. The paper places this result in the context of Cardon's inequalities and the public counterexample to the broader conjecture.

## Reading and checking the proof

- [Paper in Markdown](paper.md) and [LaTeX export](paper.tex). Sections 2–8 give the proof. Section 9 describes the formal scope, contributions and direct comparison with Yoshida.
- Import `NeonLean.L4` for `NeonLean.characterization`. The [indexed formulation](Indexed.lean) exposes the quantified statement using Lean and Mathlib definitions.
- With Lean 4.36.0 and the locked packages available, run `lake build NeonLean.L4` followed by `lake env lean Check.lean`. Read the [verification notes](VERIFICATION.md) first if network access is restricted. They include the full replay and an offline procedure.
- [Contributions](CONTRIBUTIONS.md), [third-party notices](THIRD-PARTY.md), [version history](CHANGELOG.md) and [SHA3-256 file digests](SHA3-256SUMS.txt).

## Research contributions and status

**Tyler Mills** is the human investigator and sole responsible author. **Gemini Neon** discovered the restricted characterization and developed its initial proof strategy. A GPT Astra 6.2-powered research assistant named **“Lumen”** contributed to the growth comparison and common averaging strategy, research coordination, critical mathematical review and verification planning.

**OpenAI's Astra models** worked through ChatGPT Work Mode in multiple independent research and verification agents. They developed the disk estimates, direct comparison, discrete limiting argument and two-reflection proof, implemented the Lean formalization and assisted with verification and manuscript preparation. See [the contribution record](CONTRIBUTIONS.md) and Section 9 of the paper.

The Lean checks cover the formal statements. The mathematics and exposition await independent human specialist assessment. The preprint has yet to undergo conventional peer review.

## Historical comparison

In [Yoshida’s 2013 dissertation](https://hdl.handle.net/10125/29455), Theorem 61 (p. 26) gives Cardon’s fixed-product criterion under a growth-related representation hypothesis. Theorem 71 (pp. 30–33) removes the growth restrictions from the sufficient direction of Theorem 62, which tests a single function. The mixed case of Theorem 1.1 tests all even coefficients of one product at unequal imaginary scales.

Section 9.3 of the [paper](paper.pdf) explains why these dissertation results do not directly establish the unrestricted mixed-scale criterion. This comparison leaves possible indirect deductions open and makes no claim of historical originality or priority.

## Citation and licenses

Cite **Tyler Mills**, *A fixed mixed-scale criterion for the Laguerre–Pólya class*, v1.0.2, 24 December 2026. [CITATION.cff](CITATION.cff) records the paper and software separately.

The original Lean sources and verification programs use [Apache-2.0](LICENSES/Apache-2.0.txt). The manuscript uses [CC BY 4.0](LICENSES/CC-BY-4.0.txt). See [license scope and attribution](LICENSE.md) and the [third-party notes](THIRD-PARTY.md).

The [file manifest](SHA3-256SUMS.txt) records the SHA3-256 digest of each file in the release except the manifest itself. To check a downloaded archive, extract it first and verify the files in its root directory.
