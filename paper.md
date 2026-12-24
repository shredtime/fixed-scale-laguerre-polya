# A fixed mixed-scale criterion for the Laguerre–Pólya class

**Tyler Mills** · v1.0.2 · 24 December 2026

> Theorem 1.1 has a formal proof in Lean. The exposition and its correspondence with that proof await independent specialist review.

**Abstract.** Fix a nonempty finite multiset of positive numbers. Translate a real entire function by the corresponding pairs of imaginary shifts and multiply the translates. We prove that nonnegativity of all even Taylor coefficients in the shift parameter, at every real center, characterizes locally uniform limits of real-rooted real polynomials. One may also include an even number of zero shifts. No bound on the order of the input is assumed. The main difficulty is to extract information about one factor from a test that couples several scales. Disk estimates first give finite order for normalized even products. Weighted sums on geometric grids then produce a homogeneous model whose angular inequalities exclude orders above two. Finally, removing finitely many real zeros at a time gives a signed curvature bound. Composing two reflections forces its limiting value to be constant and recovers the original function.

## 1. One prescribed test

A real entire function is a function holomorphic on the whole complex plane and real on the real axis. Write $\mathcal{LP}$ for the class of locally uniform limits on $\mathbb{C}$ of nonzero real polynomials whose complex zeros are all real. The approximating polynomials form one sequence, converging uniformly on every compact set. Nonzero constants are allowed. In particular, the constants $1/(j+1)$ approximate the zero function.

**Theorem 1.1.** Fix positive integers $m,k_1,\ldots,k_m$, an integer $r\geq 0$, real numbers $0<b_1<\cdots<b_m$, and a real $c_0>0$. Form

$$
p(X)=c_0 X^{2r}\prod_{j=1}^{m}(X^2+b_j^2)^{k_j}.
$$

List all its complex roots $\xi_1,\ldots,\xi_{2d}$ with multiplicity, where $d=r+\sum_j k_j$. For a real entire function $f$ and real $x$ put

$$
F_p(f;x,w)=\prod_{\ell=1}^{2d} f(x+\xi_\ell w),\qquad
C_{2n}(f;p)(x)=\frac{1}{(2n)!}
\left.\frac{d^{2n}}{dw^{2n}} F_p(f;x,w)\right|_{w=0}.
$$

Then for every real entire $f$,

$$
f\in\mathcal{LP}\quad\Longleftrightarrow\quad
C_{2n}(f;p)(x)\geq 0
\quad\text{for every } x\in\mathbb{R}\text{ and every integer }n\geq 0.
$$

The same $p$ serves for every center and index. The right-hand side alone implies membership for any such choice of $p$. There is no growth hypothesis on $f$.

### 1.1 The role of the scales

Let $B$ contain $k_j$ copies of $b_j$ for each $j$. Sums and products over $B$ always count repetitions. Set $L=|B|$ and $S_s=\sum_{b\in B}b^s$. The roots consist of $2r$ copies of zero and the pairs $\pm ib$ for $b\in B$. Consequently,

$$
F_p(f;x,w)=F_{B,r}(f;x,w)
=f(x)^{2r}\prod_{b\in B} f(x+ibw) f(x-ibw).
$$

We use $F_B=F_{B,0}$. The scalar $c_0$ contributes no root. With $r=0$ the prefactor is one even at a zero of $f$. The product is entire and even in $w$. Conjugation symmetry gives real coefficients at real centers. Thus the coefficient condition says precisely that the entire series $\sum_{n\geq0} C_{2n}(f;p)(x)w^{2n}$ has nonnegative coefficients. At $n=0$ it gives the value $f(x)^{2d}$.

For one pair, the value at a real shift parameter $t$ is $|f(x+ibt)|^2$. With several pairs one controls their product. Even positivity of every coefficient of a product does not in general give coefficientwise positivity of its factors. We use the information available at every real center to overcome this obstacle. The first step is to pass to the functions

$$
P_a(z)=\frac{f(a+z)f(a-z)}{f(a)^2}\qquad(a\in\mathbb{R},\ f(a)\ne0).
$$

A growth bound for all these functions leaves an ambiguity. Multiplying $f$ by an exponential of an odd entire function can leave $P_0$ unchanged. For an input normalized by $f(0)=1$, the translated products remove this ambiguity up to the linear exponential allowed in $\mathcal{LP}$. The proof of Theorem 1.1 runs through Section 8.

### 1.2 Scope and antecedents

The ordinary pair belongs to the classical theory of generalized Laguerre inequalities. Jensen studied the modulus expansion, Patrick the inequalities, and Csordas and Varga a converse with additional assumptions. Csordas and Vishnyakova (Theorem 2.3) give the unrestricted ordinary criterion. Cardon's extended Laguerre inequalities (Theorem 2.1) allow more general auxiliary polynomials under a representation hypothesis on the input. Theorem 1.1 restricts the auxiliary roots to the imaginary axis and removes the growth restriction on the real entire input. The question of particular interest is sufficiency when the prescribed multiset contains two or more distinct positive magnitudes.

The distinction matters for the wider auxiliary-polynomial question in Csordas and Vishnyakova, Conjecture 3.6. The Solved Conjectures Project gave a counterexample to that conjecture with $p(X)=X^4+X^2+1$, $f(z)=\exp(-z^4)$. The roots of this polynomial lie outside the scope of Theorem 1.1. We use neither the example nor the wider conjecture in the proof. Historical comparisons and their limitations are recorded in Section 9.

## 2. Necessity and reductions

### The coefficient test and approximation

**Lemma 2.1.** For a real entire function $f$ and a real center $x$, the Taylor expansion of $F_{B,r}(f;x,w)$ at zero converges to the product for every complex $w$. Only even powers occur, and their coefficients are real. If the test holds, then for $|w|\le R$,

$$
|F_{B,r}(f;x,w)|\le F_{B,r}(f;x,R).
$$

In particular the product is nonnegative and nondecreasing on the nonnegative real ray.

**Proof.** The product is entire in $w$ since each factor is entire. Replacing $w$ by $-w$ exchanges the two factors in every pair. Also $f(\bar z)=\overline{f(z)}$ by the identity theorem applied to $f$ and its conjugate reflection. Hence conjugating the product replaces $w$ by $\bar w$. Its Taylor series therefore has real coefficients and vanishing odd coefficients. Writing $G(w)=F_{B,r}(f;x,w)$, we have

$$
G(w)=\sum_{n=0}^{\infty}\frac{G^{(2n)}(0)}{(2n)!}w^{2n}.
$$

Absolute convergence and the coefficient inequalities give the disk bound by termwise comparison. In particular if $G$ vanishes at a positive radius, it vanishes throughout a disk and hence identically. This argument allows $G(0)=0$.

We will use the fact that products preserve nonnegativity of Taylor coefficients. Indeed, if the coefficients at degrees $2j$ of two even entire functions are $a_j$ and $b_j$, their product has coefficient $\sum_{j=0}^n a_j b_{n-j}$ at degree $2n$. Replacing $w$ by $\lambda w$ for $\lambda>0$ multiplies that coefficient by $\lambda^{2n}$.

**Proposition 2.2.** Every function in $\mathcal{LP}$ passes the prescribed test.

**Proof.** Let $q(z)=c\prod_{\nu=1}^m(z-t_\nu)$ be a nonzero real polynomial with all $t_\nu$ real, listed with multiplicity. For each occurrence of $b$ in $B$,

$$
q(x+ibw)q(x-ibw)=c^2\prod_{\nu=1}^m\big((x-t_\nu)^2+b^2w^2\big).
$$

All coefficients are nonnegative, also when $m=0$. Multiplication over $B$ and by $q(x)^{2r}$ proves the assertion for polynomials. The factor for $r=0$ is one even at a zero of $q$.

Now let $q_j$ converge locally uniformly to $f$ on $\mathbb C$. For fixed $x$ the affine maps $w\mapsto x\pm ibw$ take each compact set to a compact set. Hence the finite products converge locally uniformly in $w$, including the factors at $x$. Cauchy's formula on any fixed circle about zero gives convergence of every derivative at zero. Division by the corresponding factorial and closedness of the nonnegative real ray give the required coefficient inequalities.

We may equivalently require approximation to any positive tolerance on each closed disk centered at zero. One direction follows by compactness. In the other, choosing the $j$th polynomial with error less than $1/(j+1)$ on the disk of radius $j+1$ gives a single sequence converging uniformly on every compact set. The zero function is included by taking nonzero constants tending to zero. It passes the test because $B$ is nonempty.

### Reduction of the converse

**Lemma 2.3.** The inequalities for one prescribed test imply those for a list containing at least two distinct scales, with the zero-root multiplicity adjusted accordingly. The zero-root factor can be removed at every center.

**Proof.** Denote multiset union with repetitions by $\sqcup$ and dilation of the entries by $\lambda B$. We have

$$
F_{B\sqcup 2B,\,2r}(f;x,w)=F_{B,r}(f;x,w)F_{B,r}(f;x,2w).
$$

The coefficient rule in Lemma 2.1 gives the new inequalities from the given ones. If $b\in B$, both $b$ and $2b$ occur in the enlarged list. Thus sufficiency for mixed lists covers the single-magnitude case as well. The enlarged list is fixed before varying $x$ or the coefficient index.

For any list, $F_{B,r}(f;x,w)=f(x)^{2r}F_B(f;x,w)$. Suppose $f$ is not identically zero. The scalar is strictly positive wherever $f(x)\ne0$, so we may cancel it there. At a real zero $x_0$, take real points tending to $x_0$ where $f$ is nonzero. Such points exist because the zeros are isolated. The reduced product is jointly continuous in the center and the shift, hence uniformly continuous on a compact interval of centers times any fixed circle in the shift plane. Cauchy's formula again gives convergence of the coefficients as the center tends to $x_0$. The reduced inequalities therefore hold at $x_0$ too. The reverse implication is multiplication by the same nonnegative factor.

**Lemma 2.4.** A nonzero real entire function passing the test has only real zeros. In fact $F_B(f;x,y)>0$ for all real $x$ and all $y>0$.

**Proof.** By Lemma 2.3 the reduced inequalities hold. For fixed $x$, every factor $f(x\pm ibw)$ is a nonzero entire function of $w$, since each affine map is onto. Their finite product cannot vanish identically. Lemma 2.1 therefore gives strict positivity on the positive ray even when $f(x)=0$. If $x+iv$ were a zero with $v\ne0$, choosing any $b\in B$ and taking $y=|v|/b$ would make one of the two corresponding factors zero, a contradiction.

**Lemma 2.5.** It suffices to prove the converse for a real entire function with value one at zero and only real zeros, passing the reduced test with positive scales of maximum one. For this normalized input, the same list works for every normalized pair at a real center where the function is nonzero.

**Proof.** For $\lambda>0$ the identity $F_{\lambda B}(f;x,w)=F_B(f;x,\lambda w)$ allows us to divide all scales by their maximum. We use $B$ for the resulting list, and $L$ for its length. For real $a$ and nonzero real $c$, let $g(z)=c f(a+z)$. Then

$$
F_B(g;x,w)=c^{2L}F_B(f;a+x,w).
$$

The test is preserved for either sign of $c$. Real translation and nonzero real scalar multiplication also preserve approximation by real-rooted polynomials, since they preserve reality of the roots and translation takes compact sets to compact sets. Applying the inverse transformation gives equivalence of membership in $\mathcal{LP}$. A nonzero entire function cannot vanish on the whole real line. Choosing $a$ with $f(a)\ne0$ and $c=1/f(a)$ thus permits the normalization $f(0)=1$ after renaming the input.

Call a real center $a$ eligible if $f(a)\ne0$. At each such center set

$$
g_a(z)=\frac{f(a+z)}{f(a)},\qquad
P_a(z)=g_a(z)g_a(-z).
$$

The pair is even, real entire and equal to one at zero. Reflection exchanges the signs of the shifts, giving

$$
F_B(P_a;x,w)=F_B(g_a;x,w)F_B(g_a;-x,w).
$$

The coefficient rule gives the reduced test for $P_a$, and Lemma 2.4 gives reality of its zeros. All of these assertions hold with the same $B$. We retain the original normalized $f$ throughout. In particular a constant pair at a single center gives no reason to conclude that $f$ is constant.

### Vertical and circular comparisons

**Lemma 2.6.** Fix any eligible center $a$ as in Lemma 2.5 and write $\psi=P_a$ and $u(z)=\log|\psi(z)|$, assigning $-\infty$ at zeros. For every real $x$ and complex $w$,

$$
\begin{aligned}
\sum_{b\in B}\big(u(x+ibw)+u(x-ibw)\big)
&\le 2\sum_{b\in B}u(x+ib|w|).
\end{aligned}
$$

Moreover $V_x(y)=\sum_{b\in B}u(x+iby)$ is finite and nondecreasing for $y>0$, and

$$
V_x'(y)=\sum_{b\in B} b\,v_x'(by)\ge0,\qquad
v_x(t)=u(x+it).
$$

**Proof.** By Lemma 2.4 the pair has no zeros off the real axis, so $u$ is harmonic there by local holomorphic logarithms. For $y>0$ conjugation gives

$$
F_B(\psi;x,y)=\prod_{b\in B}|\psi(x+iby)|^2>0.
$$

Hence $2V_x(y)=\log F_B(\psi;x,y)$ is nondecreasing by Lemma 2.1. Differentiating the finite sum on the open ray gives the stated derivative inequality. This applies even when $\psi(x)=0$ and makes no assertion about differentiability at zero height. For the circle inequality use Lemma 2.1 with $R=|w|$ and take logarithms. A zero on the left gives the extended value $-\infty$. At $w=0$ the two sides agree, including when both are $-\infty$.

For the normalized pair put

$$
M(R)=\log\max_{|z|\le R}|\psi(z)|,\qquad
\Phi(R)=\log F_B(\psi;0,R),\qquad R\ge0.
$$

Both functions are nonnegative and nondecreasing, and both vanish at zero. For $M$ this follows from $\psi(0)=1$ and inclusion of disks. For $\Phi$, Lemma 2.1 shows that the continuous product at $x=0$ is nondecreasing and at least one, so its logarithm is also continuous. The maximum modulus principle allows the maximum in $M$ to be taken on the boundary. For a nonconstant pair $M(R)>0$ at every positive radius. For a constant pair $\psi=1$ both functions vanish identically.

Finally, conjugation gives $\Phi(R)=2\sum_{b\in B}u(ibR)$. Taking $x=0$ and $w=-iz$ in the disk inequality and using evenness gives

$$
\sum_{b\in B}u(bz)\le \tfrac12\Phi(R)\le L M(R)
\qquad (|z|\le R).
$$

The last bound uses $0<b\le1$ for every occurrence in $B$. These comparisons use only the original inequalities and the normalizations above. No growth estimate on $f$ or on $\psi$ has been assumed.

## 3. Finite order of the normalized pairs

Continue with $\psi=P_a$ and $u=\log|\psi|$ from Lemma 2.6. The maximum defining $M(R)$ is taken before the logarithm. It is attained on the boundary at a nonzero value of $\psi$ since $\psi(0)=1$. Thus $M(R)$ is equally the maximum of $u$ on the circle.

Our aim is a bound for $M$ at one radius in terms of its value at a strictly smaller radius. The product inequality controls a sum of logarithms. A large negative contribution from a smaller scale could mask the largest term. We address this twice, first at positive heights where $u$ is harmonic, then by averaging over disks which may meet the real zeros.

### Disk averages

**Lemma 3.1.** Let $g$ be entire with $g(0)=1$ and write $v=\log|g|$. Suppose $v\le B_0$ on the open disk $D(0,T)$, with $B_0\ge0$. If $r>0$ and $|z|+r\le T$, then

$$
\int_{D(z,r)} v\,dA\ge -\pi T^2 B_0 .
$$

If $g$ has no zero on $\overline{D(z,r)}$, then $v(z)\ge -(T/r)^2B_0$. In addition, let $h$ be entire with $h(0)=1$ and suppose

$$
k\log|h|+v\le A_0,\qquad k\ge1,\quad A_0\ge0
$$

on $D(0,T)$ away from both zero sets. Then

$$
\log|h(z)|\le A_0+(T/r)^2B_0
$$

without any exclusion of zeros from the smaller disk.

**Proof.** The zero set of a normalized entire function is discrete. Near a zero of order $m$ at $\xi$, its log modulus is $m\log|w-\xi|$ plus a continuous function. This singularity is locally integrable in area and along any circle of positive radius through $\xi$. We may assign arbitrary finite values at the zeros in these integrals.

At a point where the function is nonzero, Jensen's formula bounds the log modulus by its circular mean. Boundary zeros are allowed and have zero weight in the Jensen sum. Integrating the circular inequality gives the disk submean inequality. Indeed, rotating the disk about its center preserves area, and averaging the rotated integrals by Fubini replaces the integrand by its circular mean at each distance from the center. For a harmonic function one obtains equality.

In particular $\int_{D(0,T)} v\,dA\ge0$. The nonnegative function $B_0-v$ therefore satisfies

$$
\int_{D(z,r)}(B_0-v)\,dA
\le \int_{D(0,T)}(B_0-v)\,dA\le\pi T^2 B_0 .
$$

This gives the asserted integral bound. Where $g$ has no zeros on the smaller closed disk, the harmonic mean formula gives the lower bound at its center. For the last assertion, the mixed inequality holds almost everywhere. Integrating it over $D(z,r)$ and using the submean inequality for $\log|h|$ gives

$$
k\pi r^2\log|h(z)|\le \pi r^2 A_0+\pi T^2 B_0
$$

when $h(z)\ne0$. Divide by $k\pi r^2$ and use $k\ge1$ and nonnegativity of the right side. If $h(z)=0$, the desired upper bound holds immediately.

### Comparing two positive heights

**Lemma 3.2.** There exist $d\in(0,1/8]$ and $C>0$, depending only on $B$, such that for $q=1-2d$ and all $R>0$,

$$
u(iR)\le C M(qR).
$$

**Proof.** Choose $d$ small enough that $8d\le b$ for every $b\in B$ and $b\le1-4d$ for every $b<1$ in $B$. This is possible by finiteness and positivity. For fixed real $x$, Lemma 2.6 gives monotonicity of the sum $V_x(y)$ at positive heights. Comparing with height zero would give no useful lower bound at a real zero of $\psi$.

Fix $R>0$ and abbreviate $M_0=M(qR)$. Consider the closed disks with centers $itR$ for $1/2\le t\le1$ and common radius $dR$. Every point $z=x+iy$ in their union satisfies $|x|\le dR$ and $R/4\le y\le(1+d)R$. For each $b\in B$ the disk of radius $dR$ about $x+ibR/4$ has lowest height at least $dR$. The norm of its center plus its radius is at most $(1/4+2d)R\le qR$. Lemma 3.1 applied to $\psi$ and these disks gives

$$
V_x(y)\ge V_x(R/4)\ge -L(q/d)^2M_0 .
$$

For $b<1$ we have

$$
|x+iby|\le [d+(1-4d)(1+d)]R\le qR .
$$

Each such summand is at most $M_0$. When $u(z)<0$, the terms corresponding to scale one are also bounded above by $M_0$. Retain one copy explicitly to get $V_x(y)\le u(z)+LM_0$ in this case. Hence, including also $u(z)\ge0$,

$$
U(z)=u(z)+A M_0\ge0,\qquad A=L\big((q/d)^2+1\big)
$$

throughout the union. The function $U$ is harmonic on a neighborhood of each closed disk since all these disks lie in the open upper half-plane.

For a disk of radius $r$, the Poisson kernel at distance $\ell<r$ from its center is bounded by $(r+\ell)/(r-\ell)$. Nonnegative boundary values therefore bound a harmonic function in the concentric half-disk by three times its value at the center. Take an integer $N$ with $Nd/2\ge1/2$. Moving from $iR/2$ to $iR$ in $N$ equal steps, each of length at most $dR/2$, gives

$$
u(iR)\le U(iR)\le3^N U(iR/2)\le3^N(1+A)M_0 .
$$

The final estimate uses $R/2\le qR$. Thus $C=3^N(1+A)$ works even if $M_0=0$.

### From the axis to a full disk

**Proposition 3.3.** There are constants $K>1$ and $0<\kappa<1$ depending only on $B$ such that

$$
M(s)\le K M(\kappa s)\qquad(s>0).
$$

In particular, each nonconstant normalized pair has finite order.

**Proof.** Use the parameters from Lemma 3.2. Let $k$ denote the multiplicity of $1$ in $B$ and put

$$
Q(w)=\prod_{b\in B,\ b<1}\psi(bw).
$$

The empty product is one. For $|w|\le R$, we have $\log|Q(w)|\le LM_0$ by the gap below one. Evenness gives

$$
F_B(\psi;0,-iw)=\big(\psi(w)^k Q(w)\big)^2.
$$

By the disk inequality at center zero, its modulus is bounded by $F_B(\psi;0,R)$. Taking logarithms away from the zeros and using Lemma 3.2 yields

$$
\begin{aligned}
k u(w)+\log|Q(w)|
&\le k u(iR)+\log|Q(iR)|\\
&\le (k C+L)M_0 .
\end{aligned}
$$

For every $|z|\le(1-d)R$ use the last assertion of Lemma 3.1 with $g=Q$, $h=\psi$, $T=R$ and $r=dR$. It gives

$$
M((1-d)R)\le (k C+L+d^{-2}L)M(qR).
$$

Taking $s=(1-d)R$, $\kappa=q/(1-d)$ and $K=2+k C+L+d^{-2}L$ proves the recurrence.

For $s\ge1$ choose $n\ge0$ with $\kappa^{-n}\le s<\kappa^{-(n+1)}$. Monotonicity and iteration give

$$
M(s)\le K^{n+1}M(1)\le K M(1)s^{\log K/\log(1/\kappa)}.
$$

For $\psi\not\equiv1$, the lower bound $M(s)\ge M(1)>0$ therefore gives

$$
\begin{aligned}
0\le \rho&=\limsup_{s\to\infty}\frac{\log M(s)}{\log s}\\
&\le\frac{\log K}{\log(1/\kappa)}<\infty .
\end{aligned}
$$

We will also use the consequence that for any $A>0$ there exists $C_A>0$ such that $M(As)\le C_A M(s)$ for $s\ge1$. Indeed, choose $j\ge0$ with $A\le\kappa^{-j}$ and take $C_A=K^j$. These bounds concern the pair $\psi$. At this stage no growth bound on $f$ has been used, and a constant pair can arise from a nonconstant input.

## 4. Reverse comparison with imaginary-axis growth

The direct comparison in Lemma 2.6 gives, for $R>0$,

$$
\Phi(R)=2\sum_{b\in B}u(ibR)\le 2L M(R).
$$

For the reverse comparison one must recover control of a single function from an upper bound for a sum of dilates. We first replace the log modulus by a harmonic majorant which agrees with it on one circle. This gives control of an absolute mean, from which we can recover all the Taylor coefficients of a holomorphic lift.

### A majorant on one disk

**Lemma 4.1.** Let $R>0$ and $E\ge0$. Suppose that

$$
V(z)=\sum_{b\in B}u(bz)\le E\qquad (|z|\le2R)
$$

wherever all factors are nonzero. There exist $3R/2<s<2R$ and a function $h$ holomorphic on a neighborhood of $|z|\le s$ such that $u\le\operatorname{Re}h$ on this disk, with equality on its boundary. If $G(z)=\sum_{b\in B}h(bz)$, then

$$
\begin{aligned}
\operatorname{Re}h(0)&\le E,\\
\left\langle|\operatorname{Re}G|\right\rangle_s&\le (L+2)E ,
\end{aligned}
$$

where $\langle\cdot\rangle_s$ denotes the circular mean on $|z|=s$.

**Proof.** Each dilate $\psi(bz)$ is one at zero and has finitely many zeros in the closed disk of radius $2R$. Choose $s$ in the indicated interval avoiding all their zero moduli. In particular $\psi$ is nonzero on the chosen circle since $1\in B$.

Remove the zeros $\xi$ of $\psi$ in $|z|<s$ by dividing by the product of the disk factors

$$
\frac{s(z-\xi)}{s^2-\overline{\xi}z}
$$

with their exact multiplicities. Each has modulus one on $|z|=s$, a simple zero at $\xi$, and no pole in the closed disk. The quotient $g$, extended across the canceled zeros, is holomorphic and nonvanishing on a neighborhood of the closed disk. It satisfies $|g|=|\psi|$ on the boundary. Maximum modulus applied to $\psi/g$ gives $|\psi|\le|g|$ inside. On a slightly larger open disk $\log|g|$ is harmonic, so it is the real part of a holomorphic function $h$ there.

On the chosen circle let $W$ be the sum defining $V$ with just one occurrence of the scale one omitted. Jensen's formula at the origin for the normalized dilates gives $\langle V\rangle_s\ge0$ and $\langle W\rangle_s\ge0$. Since $V=\operatorname{Re}h+W$ there, the mean value formula gives $\operatorname{Re}h(0)\le E$. Also $\operatorname{Re}G\ge V$ there, as each dilate maps the closed disk into itself. The inequalities $V\le E$ and $E\ge0$ imply

$$
|\operatorname{Re}G|\le \operatorname{Re}G+2(E-V).
$$

Taking means and using $G(0)=Lh(0)$ proves the claim.

### Inverting the dilation sum

**Proposition 4.2.** At every $R>0$,

$$
M(R)\le C_B\Phi(2R),\qquad C_B=\frac{1+60(L+2)}{2}.
$$

**Proof.** Put $E=\Phi(2R)/2$. By evenness and the disk inequality,

$$
\left|\prod_{b\in B}\psi(bz)\right|^2
=|F_B(\psi;0,-iz)|\le F_B(\psi;0,2R)
$$

for $|z|\le2R$. Taking logarithms at nonzero factors gives the hypothesis of Lemma 4.1. Use its $s,h,G$.

For $|z|<s$, the Schwarz integral

$$
J(z)=\left\langle\frac{w+z}{w-z}\operatorname{Re}G(w)\right\rangle_s
$$

is holomorphic and has real part $\operatorname{Re}G(z)$ by the Poisson formula. Thus $G-J$ is a purely imaginary constant. For $|z|\le5R/4$ the kernel has modulus at most $(s+|z|)/(s-|z|)\le11$ and at the center it is one. Subtracting the center value gives

$$
|G(z)-G(0)|=|J(z)-J(0)|\le12(L+2)E.
$$

Write $h(z)-h(0)=\sum_{j\ge1}c_j z^j$. The coefficient of degree $j\ge1$ in $G(z)-G(0)$ is $S_j c_j$. All scales are positive and at least one is one, so $S_j\ge1$. Cauchy's estimate on $|z|=5R/4$ gives

$$
|c_j|\le 12(L+2)E(5R/4)^{-j}.
$$

On the disk of radius $R$ we may bound the resulting geometric series by $\sum_{j\ge0}(4/5)^j=5$. Consequently

$$
u(z)\le \operatorname{Re}h(0)+|h(z)-h(0)|\le [1+60(L+2)]E .
$$

Taking the maximum proves the proposition. This comparison is local in the radius and uses no finite-order estimate.

### Consequences for rescaling

**Corollary 4.3.** If $\psi\not\equiv1$, then $\Phi(R)>0$ for $R>0$ and

$$
\limsup_{R\to\infty}\frac{\log\Phi(R)}{\log R}=\rho .
$$

For every $A>0$ there exists $D_A>0$ such that $M(Ar)\le D_A\Phi(r)$ for $r\ge2$, including in the constant case.

**Proof.** Apply Proposition 4.2 at $R/2$. For a nonconstant pair, $M(R/2)>0$ forces $\Phi(R)>0$. Multiplication of a positive function by a fixed positive constant leaves its logarithmic order unchanged. The same holds for a fixed positive dilation of the argument, by the substitution $t=dR$ and $\log t/\log R\to1$. Applying these facts to the two comparisons gives equality of the orders. Finally, the dilation bound in Proposition 3.3 with factor $2A$ and Proposition 4.2 give

$$
M(Ar)\le C_{2A}M(r/2)\le C_{2A}C_B\Phi(r)
\qquad (r\ge2).
$$

For $\psi\equiv1$ both sides vanish.

## 5. Discrete homogenization

Fix a real center $a$ at which $f(a)\ne0$, and set $\psi=P_a$. If $\psi$ is constant it is identically one, and $M$ vanishes. Until the end of this section suppose $\psi$ is nonconstant. Proposition 3.3 and Corollary 4.3 give

$$
0\le \rho
=\limsup_{R\to\infty}\frac{\log M(R)}{\log R}
=\limsup_{R\to\infty}\frac{\log\Phi(R)}{\log R}
<\infty.
$$

The function $\Phi$ is nondecreasing on $[0,\infty)$ and positive on $(0,\infty)$. We will obtain a homogeneous function with exponent exactly $\rho$. The difficulty is that the limsup gives little information at the critical exponent itself. We first average over a finite geometric grid, with weights chosen just below the critical rate. Then we let the grid spacing shrink. The same normalization will keep all the shifted inequalities and prevent collapse to zero.

### The holomorphic lift and its tests

Write $U=\{w\in\mathbb C\mid \Re w>0\}$. Use the principal power on $U$. For a function $H$ on $U$ put $h=\Re H$. Say that $H$ satisfies the tests with mass $m$ if

$$
\begin{aligned}
2\sum_{b\in B}h(b)&=m,\\
\sum_{b\in B}h(by-ix)&\le \sum_{b\in B}h(bt-ix),\\
\sum_{b\in B}\big[h(bw-ix)+h(b\bar w-ix)\big]
&\le 2\sum_{b\in B}h(b|w|-ix).
\end{aligned}
$$

Here $x$ ranges over all real numbers, $0<y\le t$, and $w\in U$. Every argument belongs to $U$. All sums count multiplicity. These relations pass to nonnegative linear combinations with the corresponding combination of masses, and to simultaneous pointwise limits with convergent masses.

**Lemma 5.1.** There exists a holomorphic $G$ on $U$ with $\Re G(w)=u(iw)$ and $G(t)$ real for $t>0$. For every $R>0$ the function $G_R(w)=G(Rw)$ satisfies the tests with mass $\Phi(R)$. For each $z\in U$ there exist a neighborhood $V$ of $z$ in $U$ and a constant $C>0$ such that

$$
|G_R(w)|\le C\Phi(R)\qquad(w\in V,\ R\ge2).
$$

**Proof.** Since the zeros of $\psi$ are real, $u(iw)$ is harmonic on $U$. The involution $w\mapsto(1-w)/(1+w)$ takes $U$ onto the unit disk. Taking a harmonic conjugate there and pulling back gives a holomorphic $J$ with the desired real part. Evenness and reality of $\psi$ give $u(i\bar w)=u(iw)$. Thus

$$
G(w)=\frac{J(w)+\overline{J(\bar w)}}{2}
$$

retains this real part and is real on the positive ray.

At $x=0$ the logarithm of the positive product defining $\Phi(R)$ is $2\sum_b u(ibR)$, which is the mass identity. At the real center $Rx$, the vertical comparison of Lemma 2.6 at positive heights $Ry$ and $Rt$ gives the second test. For the third, the nonnegative coefficients give

$$
|F_B(\psi;Rx,Rw)|\le F_B(\psi;Rx,R|w|).
$$

Conjugating the lower shift replaces its modulus by that of $\psi(Rx+ibR\bar w)$. Both shifts now have positive imaginary part, so taking logarithms gives the stated inequality even when $\psi(Rx)=0$.

For any fixed $\lambda>0$ there is $D_\lambda>0$ with

$$
M(\lambda R)\le D_\lambda\Phi(R)\qquad(R\ge2).
$$

This is Corollary 4.3, obtained by applying the dilation estimate with multiplier $2\lambda$ at $R/2$ and then the reverse comparison. To control the imaginary part of the lift we also need its value at the center of a disk. The disk of radius $s/2$ centered at $is$ is zero-free for $s>0$ and lies in the disk of radius $2s$ about zero. The disk lower bound of Lemma 3.1 and the definition of $M$ give

$$
-16M(2s)\le u(is)\le M(2s).
$$

Choose $c=(|z|^2+1)/(2\Re z)$, so $|z-c|<c$, and let $\eta=(c-|z-c|)/2$. On $|w-c|<c$ we have $\Re G_R(w)\le M(2cR)$, and $|G_R(c)|\le16M(2cR)$ since the central value is real. Borel–Carathéodory now gives, for $|w-z|<\eta$,

$$
|G_R(w)|\le \frac{34c}{\eta}M(2cR)
\le \frac{34c}{\eta}D_{2c}\Phi(R).
$$

All constants here are independent of the geometric grid to be chosen.

### A stopping rule near the critical rate

**Lemma 5.2.** Fix $d>1$ and put $r_k=2d^k$, $X_k=\Phi(r_k)$, $q=d^\rho$. For $c>q$ there exists $C>0$ with $X_k\le Cc^k$ for all $k$. For $0<c<q$ and every $C>0$ some $k$ satisfies $X_k>Cc^k$.

**Proof.** For $c>q$ put $\alpha=\log c/\log d>\rho$. The limsup gives $\Phi(R)\le R^\alpha$ eventually. Substitution of $r_k$ proves the bound after increasing the constant for finitely many terms. For $c<1$ the lower assertion follows from $X_k\ge X_0>0$. If $1\le c<q$ and $X_k\le Cc^k$ for all $k$, choose $d^k\le R<d^{k+1}$ for $R\ge1$. Now $\alpha=\log c/\log d\ge0$, and monotonicity gives

$$
\Phi(R)\le X_{k+1}\le Cc^{k+1}\le CcR^\alpha.
$$

This contradicts $\alpha<\rho$.

**Lemma 5.3.** With $X_k$ and $q$ as in Lemma 5.2, take $0<p<q$ and $\delta>0$ such that $q<p(1+\delta)$. Define

$$
T(p,N)=\sum_{0\le k<N}\frac{X_k}{p^k}.
$$

For every $K>0$ there exists $N$ for which

$$
T(p,N)\ge K,\qquad \frac{X_N}{p^N}\le\delta T(p,N).
$$

**Proof.** Lemma 5.2 at rate $p$ supplies a single term larger than $K$. Thus $T(p,m)\ge K$ for some $m$. If the second inequality always failed from $m$ onward, then $T(p,n+1)>(1+\delta)T(p,n)$ for all $n\ge m$. In particular

$$
X_{m+j}>\delta K p^m\big[p(1+\delta)\big]^j
\qquad(j\ge0).
$$

Choosing $q<c<p(1+\delta)$ contradicts the upper bound in Lemma 5.2 for large $j$.

For $j\ge0$ choose

$$
\varepsilon_j=\frac1{j+1},\qquad
p_j=\frac{q}{1+\varepsilon_j},\qquad
\delta_j=2\varepsilon_j.
$$

Apply Lemma 5.3 with $K=j+1$ and denote the resulting index by $N_j$. Then, with $T_j=T(p_j,N_j)$,

$$
p_j\longrightarrow q,\qquad
T_j\longrightarrow\infty,\qquad
\frac{X_{N_j}}{p_j^{N_j}T_j}\longrightarrow0.
$$

These are finite sums at varying rates. Their construction makes no assumption about convergence of the series at $p=q$.

### A common limit on each grid

**Lemma 5.4.** For each $d>1$ there is a holomorphic $H_d$ on $U$, real at $1$, satisfying the tests with mass one and

$$
H_d(dz)=d^\rho H_d(z)\qquad(z\in U).
$$

The family of these functions is locally bounded by constants independent of $d$.

**Proof.** Write $J_k=G_{r_k}$ and form

$$
V_j(z)=\frac1{T_j}\sum_{0\le k<N_j}\frac{J_k(z)}{p_j^k}.
$$

Each $V_j$ is holomorphic, is real at $1$, and satisfies the tests with mass one. The estimate of Lemma 5.1 on $V$ gives $|J_k|\le C X_k$, hence $|V_j|\le C$ there. The same pointwise estimate holds wherever a single constant bounds $|G_R|/\Phi(R)$ for all $R\ge2$.

The identity $J_k(dz)=J_{k+1}(z)$ makes the difference telescope exactly. Writing $N=N_j$ and $p=p_j$ we obtain

$$
V_j(dz)-pV_j(z)=\frac p{T_j}
\left(\frac{J_N(z)}{p^N}-J_0(z)\right).
$$

For each $z\in U$, the first omitted term after division by $T_j$ has modulus at most $C X_N/(p^N T_j)$, which tends to zero. The initial term $J_0(z)/T_j$ also tends to zero. Since $p_j\to q$, the whole difference tends to zero.

For clarity, fix one ultrafilter on the natural numbers containing every tail. Each pointwise sequence lies in a compact disk, so it has a limit along this ultrafilter. Use this same ultrafilter at every point, and call the resulting function $H_d$. This choice keeps the tests for every $x,y,t,w$ simultaneously and preserves the bounds, with the same constants.

We recall why this convergence is locally uniform. On a disk of radius $2s$ about $z$ contained in $U$ where the functions are bounded by $C$, Cauchy's estimate bounds their derivatives on the concentric disk of radius $s$ by $C/s$. Hence the oscillation between $z$ and $v$ in the smaller disk is at most $C|v-z|/s$, and the pointwise limit inherits the same estimate. Choosing $v$ sufficiently close to $z$ and using convergence at $z$ now gives uniform approximation on a neighborhood for each prescribed tolerance. A finite covering gives convergence on compact sets along the ultrafilter. Cauchy's integral formula gives holomorphicity of the limit. This argument uses compactness and gives no assertion of ordinary convergence of the entire sequence of averages.

Taking the common limit in the endpoint identity yields the claimed dilation law. The bound $|H_d|\le C$ on $V$ holds for every $d$.

### Refining the grid

**Proposition 5.5.** The function $H(w)=Aw^\rho$ on $U$ satisfies the tests with mass one, where

$$
A=\frac1{2S_\rho}>0.
$$

**Proof.** The single relation for a fixed $d$ permits a periodic factor in the logarithm of the radius. To recover all radii, take $d_n=1+1/(n+1)$. By the uniform bounds and the compactness argument of Lemma 5.4, take a common locally uniform limit $H$ of $H_{d_n}$ on $U$ along the chosen ultrafilter. It is holomorphic, real at $1$, and satisfies the tests with mass one.

For $y\ge1$ choose $m_n\ge0$ integral with $d_n^{m_n}\le y<d_n^{m_n+1}$. Then $s_n=d_n^{m_n}$ lies between $y/d_n$ and $y$ and tends to $y$. Iteration on the $n$th grid gives

$$
H_{d_n}(s_n)=s_n^\rho H_{d_n}(1).
$$

Since the arguments stay in the compact interval $[1,y]\subset U$, locally uniform convergence and continuity give $H(y)=y^\rho H(1)$. The identity theorem extends this equality to $U$ with the principal power. Setting $A=H(1)\in\mathbb R$ in the mass identity gives $2AS_\rho=1$. Thus the limit is nonzero. This construction works also at order zero for a nonconstant pair.

## 6. The homogeneous profile and angular rigidity

We now assume $\rho>0$. The inequalities from Proposition 5.5 determine both the behavior at the real axis and the obstruction to superquadratic growth. We first record their consequences for a continuous subharmonic model. The order bound itself will use the inequalities directly.

### Extending the profile

**Lemma 6.1.** The function

$$
W(x+iy)=A\Re\big((|y|-ix)^\rho\big),\qquad W(0)=0,
$$

is continuous, even, invariant under conjugation and harmonic off the real axis. It satisfies $W(tz)=t^\rho W(z)$ for $t>0$, $W(i)=A$ and $\sum_b W(ib)=1/2$. For $t>0$ and $0\le\theta\le\pi$,

$$
W(te^{i\theta})=At^\rho\cos\big(\rho(\theta-\pi/2)\big).
$$

For every real $x$ and every complex $w$ it satisfies

$$
\sum_b \big[W(x+ibw)+W(x-ibw)\big]
\le 2\sum_b W(x+ib|w|).
$$

**Proof.** On the upper half-plane the formula is the real part of $A(-iz)^\rho$. Reflection gives the lower half-plane formula. The arguments of the power lie in the closed right half-plane, where the only potential singularity is zero. Continuity there follows from $\rho>0$, and both traces at a nonzero real $x$ equal $A|x|^\rho\cos(\rho\pi/2)$. Replacing $z$ by $-z$ conjugates the argument of the power and leaves its real part unchanged, which gives evenness. Positive homogeneity and the polar formula follow by taking the modulus and the argument of $-iz$ in the upper half-plane and passing to the boundary. The normalization is Proposition 5.5.

When $\Re w>0$, the two terms on the left are the real parts of $H(bw-ix)$ and $H(b\bar w-ix)$. The third test gives the inequality. Replacing $w$ by $-w$ exchanges the terms and covers $\Re w<0$. For $\Re w=0$ approach from the right and use continuity of $W$. In particular, the inequality at $w=i$ uses no limiting values of singular logarithms on the real axis.

### The boundary sign and subharmonicity

**Lemma 6.2.** We have $\sin(\rho\pi/2)\ge0$, and $W$ is subharmonic on the whole plane.

**Proof.** At $x=1$ the second test says that

$$
Y(y)=A\sum_b\Re\big((by-i)^\rho\big)
$$

is nondecreasing for $y>0$. The displayed expression extends differentiably through zero since $-i$ is away from the branch cut. Thus

$$
0\le Y'(0)=A\rho S_1\Re\big((-i)^{\rho-1}\big)
=A\rho S_1\sin(\rho\pi/2).
$$

The prefactor is positive. This is a derivative of an explicit power function obtained after passage to the limit.

We verify the local circle submean inequality. Away from the axis there is equality by harmonicity. Near $x>0$ the harmonic function

$$
h(z)=A\cos(\rho\pi/2)\Re(z^\rho)
$$

touches $W$ at $x$. In the upper half of a sufficiently small neighborhood, with $\theta=\arg z$, the difference is

$$
W(z)-h(z)=A|z|^\rho\sin(\rho\pi/2)\sin(\rho\theta)\ge0,
$$

since $0\le\rho\theta\le\pi$ there. Conjugation gives the same inequality below the axis. The mean property of $h$ now yields the submean inequality at $x$, and evenness treats $x<0$. At the origin, evenness and the polar formula give for every $t>0$

$$
\begin{aligned}
\frac1{2\pi}\int_0^{2\pi}W(te^{i\theta})\,d\theta
&=\frac{At^\rho}{\pi}\int_0^\pi
\cos\big(\rho(\theta-\pi/2)\big)\,d\theta\\
&=\frac{2At^\rho}{\pi\rho}\sin(\rho\pi/2)\ge W(0).
\end{aligned}
$$

For completeness the local criterion also gives comparison on every disk. Let $v$ be continuous on a closed disk of center $z_0$ and radius $R$, harmonic in its interior, and at least $W$ on the boundary. If $W-v$ is positive somewhere, choose $\epsilon>0$ so small that this value exceeds $\epsilon R^2$. Then $W-v+\epsilon|z-z_0|^2$ has an interior maximum. On every sufficiently small circle about that point its mean exceeds its central value by at least $\epsilon$ times the squared radius, a contradiction.

### Three exclusions

**Proposition 6.3.** At every eligible real center the normalized pair has order at most two. For each $p>2$ one has $M(R)\le R^p$ eventually, and in particular $M(R)=o(R^4)$.

**Proof.** A constant pair has $M=0$. For a nonconstant pair it remains to rule out $\rho>2$.

If $2<\rho<4$, the sine in Lemma 6.2 is negative, contradicting the positive-height test.

If $\rho=4$, then $W(z)=A\Re(z^4)$ on the whole plane. With $w=i$ in Lemma 6.1 the left side minus the right side is

$$
\begin{aligned}
&A\sum_b\big[(x-b)^4+(x+b)^4-2\Re((x+ib)^4)\big]\\
&\qquad=24Ax^2 S_2.
\end{aligned}
$$

It is strictly positive at $x=1$.

If $\rho>4$, set $\phi=2\pi/\rho$ and $w=e^{i\phi}$. Then $0<\phi<\pi/2$, so the third test applies directly. Its discrepancy is

$$
\begin{aligned}
D(x)=A\Re\sum_b\big[
 &(bw-ix)^\rho+(b\bar w-ix)^\rho\\
 &-2(b-ix)^\rho\big]\le0.
\end{aligned}
$$

All bases lie in $U$. At zero the two rotated arguments have principal arguments $\phi$ and $-\phi$, and $\rho\phi=2\pi$, so each discrepancy vanishes. Thus $D$ has a maximum at zero. Differentiating twice in the real center brings down the factor $-\rho(\rho-1)$. As $\cos((\rho-2)\phi)=\cos(2\phi)$ we get

$$
D''(0)=2A\rho(\rho-1)\big(1-\cos(2\phi)\big)S_{\rho-2}>0.
$$

Each summand contributes strictly positively. This contradicts the maximum and completes the exclusions.

Finally the definition of the limsup gives $M(R)\le R^p$ for all sufficiently large $R$ whenever $p>2$. Taking $p=3$ yields $0\le M(R)/R^4\le1/R$ eventually. This last estimate is the growth input needed for finite zero removal. It concerns the normalized pair and requires no finite-type estimate at order two.

## 7. Finite zero removal and the sign of the curvature

Return to the normalized real entire function $f$ with $f(0)=1$. By Lemmas 2.4 and 2.5 its zeros are real. Write $Z$ for the set of these zeros, retaining their signs, and $m(t)$ for the multiplicity of $t\in Z$. A real center $a$ is eligible if $f(a)\ne 0$. The same normalized scale multiset $B$ works for every eligible center. For each such $a$, Section 6 gives

$$
M_a(R)=\log\max_{|z|\le R}|P_a(z)|=o(R^4).
$$

This includes $P_a\equiv1$. Our task is to extract information about $f$ from all these estimates. In particular we need to compare the effect of removing zeros at different centers. We therefore choose a single sequence of finite subsets of $Z$, independently of $a$.

### Removing the signed zeros

For each positive integer $N$ put

$$
Z_N=\{t\in Z\mid |t|\le N\},\qquad
Q_N(z)=\prod_{t\in Z_N}(1-z/t)^{m(t)}.
$$

The set is finite by isolation of the zeros, and excludes zero by normalization. Empty products are one.

**Lemma 7.1.** There is a real entire function $K_N$ with $f=Q_N K_N$ such that $K_N$ has no zeros on the closed disk $|z|\le N$. On $|z|<N$ it has a holomorphic logarithm $g_N$ with $g_N(0)=0$ and $g_N(\bar z)=\overline{g_N(z)}$.

**Proof.** At each $t\in Z_N$, the factor $1-z/t$ has a simple zero and every other linear factor is nonzero. The order of $Q_N$ at $t$ is precisely $m(t)$. Division gives a removable singularity with nonzero extended value, including when $|t|=N$. This defines $K_N$ on the plane and $K_N(0)=1$. Reflection across the real axis holds near zero by division and everywhere by uniqueness.

On the open disk, lift the harmonic function $\log|K_N|$ to the real part of a holomorphic function. Subtract its value at zero to obtain $g_N$. The real part is unchanged since $\log|K_N(0)|=0$. The holomorphic function $K_N e^{-g_N}$ has constant modulus one and value one at the origin, so is identically one. The reflected logarithm agrees with $g_N$ near zero by local injectivity of the exponential and hence on the disk. We need no compatibility of logarithms at different cutoffs.

For real $|y|<N$ write $D_N(y)=\operatorname{Re}g_N''(y)$. For an eligible $a$ set $\kappa_a=(f'/f)'(a)$, a real number. Logarithmic differentiation off the zeros, first at complex points in the disk and then at a real center, gives

$$
\begin{aligned}
g_N'(z)&=\frac{f'(z)}{f(z)}+\sum_{t\in Z_N}\frac{m(t)}{t-z},\\
g_N''(a)&=D_N(a)=\kappa_a+\sum_{t\in Z_N}\frac{m(t)}{(t-a)^2},
\qquad |a|<N.
\end{aligned}
$$

In the first formula $|z|<N$ and $f(z)\ne0$. The second requires $f(a)\ne0$. The function $D_N$ itself is continuous even at removed zeros in the interval.

### A fourth-order estimate for each center

For eligible $a$ define

$$
Q_{N,a}(z)=\prod_{t\in Z_N}
\left(1-\frac{z^2}{(t-a)^2}\right)^{m(t)}.
$$

Pairing $f=Q_N K_N$ at $a$ gives an identity of entire functions

$$
P_a(z)=Q_{N,a}(z)\frac{K_N(a+z)K_N(a-z)}{K_N(a)^2}.
$$

Indeed $Q_N(a)K_N(a)=f(a)\ne0$, and pairing the two linear factors associated with $t$ gives exactly the displayed quadratic. This computation cancels only factors evaluated at the center. Equidistant zeros contribute additively. More generally the order of $P_a$ at real $v$ is $m(a+v)+m(a-v)$, with $m$ extended by zero away from $Z$, since both affine changes of variable have nonzero derivative.

For $|a|<N/2$ and $|z|<N/2$, the quotient pair is $\exp H_{N,a}(z)$, where

$$
H_{N,a}(z)=g_N(a+z)+g_N(a-z)-2g_N(a).
$$

**Lemma 7.2.** At fixed eligible $a$ the errors

$$
E_{N,a}(z)=H_{N,a}(z)-D_N(a)z^2
$$

tend to zero uniformly on each compact subset of the plane as the disks expand. In particular, for every fixed $y\in\mathbb R$,

$$
D_N(a+y)+D_N(a-y)-2D_N(a)\longrightarrow0.
$$

**Proof.** Take $N>2|a|$. On $|z|=3N$ one has $2|t-a|\le 3N$ for every $t\in Z_N$. The reverse triangle inequality gives

$$
\left|1-\frac{z^2}{(t-a)^2}\right|
\ge \frac{|z|^2}{|t-a|^2}-1\ge1.
$$

The entire quotient pair thus has modulus at most $\exp M_a(3N)$ on this circle and throughout its disk by maximum modulus. We take a logarithm only on the inner disk, obtaining $\operatorname{Re}H_{N,a}\le M_a(3N)$ there.

Write $M=M_a(3N)$. Since $H_{N,a}(0)=0$, the Borel–Carathéodory theorem with real-part bound $M+1$ gives $|H_{N,a}|\le 2(M+1)$ on $|z|=N/4$. The function is even and its second derivative at zero is $2g_N''(a)=2D_N(a)$. For $|z|\le R$ and $N\ge8R$, Cauchy's estimates and a geometric series therefore give

$$
\begin{aligned}
|E_{N,a}(z)|
&\le 2(M+1)\sum_{j\ge4}(4R/N)^j\\
&\le 4(M+1)(4R/N)^4 .
\end{aligned}
$$

This tends to zero by the fourth-power estimate at the start of the section. Fix an open disk containing $y$ with compact closure. After omitting finitely many indices the errors are holomorphic on a neighborhood of that closure. Their second derivatives tend to zero at $y$ by Cauchy's formula. Taking real parts gives the asserted difference relation, even if $a+y$ or $a-y$ belongs to $Z$.

One consequence is ordinary locally uniform convergence

$$
Q_{N,a}(z)e^{D_N(a)z^2}\longrightarrow P_a(z).
$$

Indeed, on each fixed compact set and for all sufficiently large $N$, the left side equals $P_a(z)e^{-E_{N,a}(z)}$. This identity also holds at the zeros of $P_a$.

### Retaining a finite part of the zero set

**Lemma 7.3.** For every positive integer $K$ one has $D_K(y)\le0$ throughout $-K<y<K$. At each eligible $a$ the series below converges and

$$
D_N(a)\longrightarrow
D(a)=\kappa_a+\sum_{t\in Z}\frac{m(t)}{(t-a)^2}\le0 .
$$

**Proof.** Fix an eligible center $|a|<K$ and a real height $y$. For sufficiently large $N\ge K$, the paired identity at $iy$ has strictly positive finite factors and a nonzero exponential. It gives

$$
\begin{aligned}
\log|P_a(iy)|
&=\operatorname{Re}E_{N,a}(iy)-D_N(a)y^2\\
&\quad+\sum_{t\in Z_N}m(t)\log\left(1+\frac{y^2}{(t-a)^2}\right).
\end{aligned}
$$

Replace $D_N(a)$ by $D_K(a)$ plus the contribution from $Z_N\setminus Z_K$. Each of these additional zeros contributes

$$
m(t)\left[\log(1+v)-v\right]\le0,\qquad v=\frac{y^2}{(t-a)^2}.
$$

Discard these terms and let $N$ tend to infinity with $K,a,y$ fixed. Lemma 7.2 yields

$$
\begin{aligned}
\log|P_a(iy)|&\le -D_K(a)y^2\\
&\quad+\sum_{t\in Z_K}m(t)\log\left(1+\frac{y^2}{(t-a)^2}\right).
\end{aligned}
$$

For $y>0$ the sum is bounded above by $Cy$, where $C=2\sum_{t\in Z_K}m(t)/|t-a|$. This follows from $\log(1+u^2)\le 2|u|$. Since $P_a$ is even and has no nonreal zeros, the radial test at zero gives, for every $s>0$,

$$
\begin{aligned}
0&\le \tfrac12 \log F_B(P_a;0,s)\\
 &=\sum_{b\in B}\log|P_a(ibs)|\\
 &\le -D_K(a)S_2s^2+CS_1s .
\end{aligned}
$$

The first inequality uses the nonnegative coefficients and constant term one. If $D_K(a)>0$, then $S_2>0$ allows a single choice $s>CS_1/(D_K(a)S_2)$ contradicting the estimate. This uses only the sign of the sum over all the scales.

At fixed $K$ the eligible centers are dense in $(-K,K)$. Continuity of $D_K$ gives the same sign at all other points there. Finally at eligible $a$ each finite subsum of the nonnegative inverse-square series is bounded by $-\kappa_a$, by taking $K>|a|$ large enough to include the chosen zeros. The nested sets exhaust $Z$, so the sums converge to the full sum. The curvature formula now proves the claim.

## 8. Two reflections and recovery of the original function

### The same curvature at every eligible center

**Lemma 8.1.** There is a number $\gamma\ge0$ such that $D(a)=-2\gamma$ at every eligible center $a$.

**Proof.** The origin is eligible. Apply the difference relation of Lemma 7.2 at center $a$ with displacement $y+a$, and at center zero with displacement $y$. Subtraction cancels $D_N(-y)$ because we removed the same signed zeros at both centers. Lemma 7.3 then gives, for each fixed real $y$,

$$
D_N(y+2a)-D_N(y)\longrightarrow d=2(D(a)-D(0)).
$$

Suppose $d>0$. For any fixed positive integer $j$, add the limits at $y=0,2a,\ldots,2(j-1)a$ to obtain

$$
D_N(2ja)\longrightarrow D(0)+jd .
$$

Choose $j$ so that the right side is positive. For all sufficiently large $N$ the point $2ja$ lies in $(-N,N)$, contradicting the sign in Lemma 7.3. Replacing $y$ by $y-2a$ and reversing the difference gives increment $-d$ for step $-2a$, so $d<0$ is equally impossible. This reasoning only uses a finite number of fixed points at a time. They may include removed zeros. Now put $\gamma=-D(0)/2$.

For every eligible $a$, the actual complex derivatives $g_N''(a)$ thus converge to $-2\gamma$, by their reality for $N>|a|$. The factor of two arises because the logarithm of the pair has quadratic coefficient $g_N''(a)$ after removal, whereas $g_N$ itself has quadratic Taylor coefficient $g_N''(a)/2$ at $a$.

### Recovery from finite products

Set $\beta=f'(0)\in\mathbb R$. Write $\lambda_N$ for the linear coefficient in the exponential below. Define

$$
\begin{aligned}
\lambda_N&=g_N'(0)=\beta+\sum_{t\in Z_N}\frac{m(t)}{t},\\
A_N(z)&=Q_N(z)\exp\left(\lambda_Nz+\tfrac12 D_N(0)z^2\right).
\end{aligned}
$$

The signed first moment in $\lambda_N$ need not be bounded by the inverse-square estimate. The cancellation with $Q_N$ is essential.

**Lemma 8.2.** The family $A_N$ is uniformly bounded on each compact set. Along a common ultrafilter on the positive integers containing all cofinite sets it converges locally uniformly to $f$.

**Proof.** Let $C=-(f'/f)'(0)$. Lemma 7.3 and the curvature formula give

$$
0\le\sum_{t\in Z_N}\frac{m(t)}{t^2}\le C,\qquad
-C\le D_N(0)\le0.
$$

For any complex $v$, squaring and using $1+s\le e^s$ for real $s$ gives

$$
|1-v|\le\exp\left(\tfrac12|v|^2-\operatorname{Re}v\right).
$$

Applying this at $v=z/t$ cancels the signed sum in the exponential of $A_N$. Thus for $|z|\le R$,

$$
\begin{aligned}
|A_N(z)|
&\le\exp\left(
\beta\operatorname{Re}z+
\frac{|z|^2}{2}\sum_{t\in Z_N}\frac{m(t)}{t^2}
+\frac{D_N(0)}2\operatorname{Re}(z^2)\right)\\
&\le\exp\left(|\beta|R+CR^2\right).
\end{aligned}
$$

Fix one ultrafilter $\mathcal U$ containing the cofinite sets. For each $z$, compactness of a closed disk containing all the values $A_N(z)$ gives a limit $G(z)$ along $\mathcal U$. The same filter works for all $z$. On any fixed disk the preceding bound on a larger disk gives a uniform derivative bound by Cauchy's estimates. The resulting Lipschitz bound passes to $G$ pointwise. A finite net in the smaller closed disk and intersection of finitely many sets in $\mathcal U$ give uniform convergence there. Cauchy's formula now shows that $G$ is entire and gives local uniform convergence of the derivatives along $\mathcal U$.

Since $G(0)=f(0)=1$, choose a disk about zero of radius less than one on which both are nonzero. On this common disk for every $N$ we have

$$
A_N(z)=f(z)\exp\left(\lambda_Nz+\tfrac12 D_N(0)z^2-g_N(z)\right).
$$

In particular all $A_N$ are nonzero there. Write $\ell_h=h'/h$ on this disk. Division on compact subsets gives $\ell_{A_N}\to\ell_G$ locally uniformly along $\mathcal U$, since $|G|$ is bounded below by a positive constant on each such subset. Another application of Cauchy's formula gives the corresponding convergence of derivatives. The displayed identity yields

$$
\begin{aligned}
\ell_{A_N}(0)&=\ell_f(0),\\
\ell_{A_N}'(z)-\ell_f'(z)&=g_N''(0)-g_N''(z).
\end{aligned}
$$

At every real point of the disk the last difference tends to zero by Lemma 8.1. An ordinary limit gives the same limit along $\mathcal U$. By the identity theorem $\ell_G'=\ell_f'$ on the whole disk. Equality of the initial logarithmic derivatives gives $\ell_G=\ell_f$, so $G/f$ is constant there. Its value is one at zero. The identity theorem on the plane now gives $G=f$.

### Polynomial approximation and the characterization

**Lemma 8.3.** If $Q$ is one of the finite products $Q_N$, $b\in\mathbb R$ and $q\le0$, then $Q(z)\exp(bz+qz^2)$ belongs to the Laguerre–Pólya class.

**Proof.** For positive integers $j$ take the real polynomials

$$
Q(z)\left(1+\frac{bz+qz^2}{j}\right)^j .
$$

Each has value one at zero. If the factor in parentheses vanished at $z=x+iy$ with $y\ne0$, the imaginary part would give $b+2qx=0$. The real part would then give $j=q(x^2+y^2)\le0$, a contradiction. This includes the linear and constant degeneracies. The convergence is locally uniform since $u=bz+qz^2$ is bounded on each compact set and $j\log(1+u/j)=u+O(|u|^2/j)$ there for all sufficiently large $j$, using the branch near one.

**Completion of Theorem 1.1.** By Lemmas 7.3 and 8.3 each $A_N$ belongs to the class. Given a closed disk and $\varepsilon>0$, Lemma 8.2 supplies an index $N$ with error less than $\varepsilon/2$ on that disk. Hold this $N$ fixed and choose the polynomial index in Lemma 8.3 to obtain the same tolerance for approximation of $A_N$. The triangle inequality gives error less than $\varepsilon$ for $f$. Taking disks of radius $k$ and tolerances $1/k$ for positive integers $k$ produces a single ordinary locally uniformly convergent sequence of real-rooted polynomials.

For a nonzero original input the normalization was a real translation and division by a nonzero real value. Reversing both operations preserves real-rootedness and local uniform convergence. The zero function is a limit of nonzero constants. Thus sufficiency holds without a growth assumption on the original input, and Proposition 2.2 completes the equivalence.

### Ordinary convergence of the explicit cutoffs

The next strengthening is separate from the proof of the characterization. It concerns the approximants themselves, even when the Gaussian coefficient is fixed at its limiting value.

**Proposition 8.4.** For the normalized $f$ above, both $A_N$ and

$$
Q_N(z)\exp(\lambda_Nz-\gamma z^2)
$$

converge locally uniformly to $f$ along the ordinary sequence of positive integers. Every member of the second family also belongs to the Laguerre–Pólya class.

**Proof.** Fix $z$ with $f(z)\ne0$. For each nonzero factor choose the pointwise logarithm with argument in $(-\pi,\pi]$, including the value $\pi$ on the negative real axis. Define

$$
h_t(z)=m(t)\bigl(\log(1-z/t)+z/t\bigr),\qquad t\in Z.
$$

For $|v|\le1/2$ the power series for the logarithm gives

$$
|\log(1-v)+v|\le\frac{|v|^2}{2(1-|v|)}\le |v|^2 .
$$

Only finitely many $t\in Z$ have $|t|\le2|z|$. Outside this set $|h_t(z)|\le m(t)|z|^2/t^2$, so Lemma 7.3 gives absolute summability. Exponentiating finite sums term by term gives the exact identity

$$
A_N(z)=\exp\left(\sum_{t\in Z_N} h_t(z)
+\beta z+\tfrac12 D_N(0)z^2\right).
$$

No addition formula for branches of the logarithm is required. This proves existence of an ordinary pointwise limit, which equals $f(z)$ by Lemma 8.2. At zeros of $f$ the products eventually vanish. The uniform bounds and finite-net argument from Lemma 8.2 promote this ordinary pointwise convergence to local uniform convergence. Finally,

$$
\exp\left(\left[-\gamma-\tfrac12 D_N(0)\right]z^2\right)\longrightarrow1
$$

locally uniformly by Lemma 8.1. Multiplying $A_N$ by this factor proves the second assertion, and Lemma 8.3 gives membership for each fixed cutoff.

## 9. Formal verification, contributions and prior work

### 9.1 Scope of the formal proof

Theorem 1.1 corresponds to `NeonLean.characterization` in Lean 4.36.0 with a pinned revision of Mathlib. The formal statement fixes a nonempty, strictly increasing list of positive scales and assigns each a positive multiplicity. It forms the polynomial with its scalar and zero-root factor, then takes a product over its complex roots with multiplicity. At every real center the test requires every normalized even derivative at zero, including order zero, to equal a nonnegative real number. The other side asks for one sequence of nonzero real polynomials with only real zeros, converging locally uniformly to the given function.

The formal proof and this exposition follow the same main route. Disk estimates and inversion of the dilation sum give the growth comparison. Discrete averages give the homogeneous model and its angular constraints. Finite zero removal and two reflections then recover the input. Earlier arguments using continuous averages and Hadamard factorization are outside the scope of this verification. The full subharmonic profile in Section 6 and the ordinary convergence in Proposition 8.4 strengthen what the characterization requires.

Lean checks the formal statement and its proof. The translation of the mathematical question into that statement, the prose arguments here and the historical comparisons still require human review.

### 9.2 Research contributions

The human investigator and responsible author, Tyler Mills, selected the problem, directed the investigation and formalization, preserved successive drafts and requested independent checks.

Gemini Neon, the AI model used during the original investigation, discovered the restricted characterization and developed its initial proof strategy. This included symmetrization, the finite-order argument and the analysis of high orders. Some early arguments had gaps, and Neon contributed subsequent corrections.

A GPT Astra 6.2-powered research assistant named “Lumen” contributed to the growth comparison and a common averaging strategy, as well as research coordination, critical mathematical review and verification planning.

The investigator suggested comparing positive heights and averaging in the recurrence, and relayed reviewer proposals on local factor removal, coefficient recovery and the use of common cutoffs.

OpenAI's Astra models, operating through ChatGPT Work Mode in multiple independent research and verification agents, developed the disk estimates, direct comparison, discrete limiting argument and two-reflection proof. They implemented the Lean formalization and assisted with verification, critical review and manuscript preparation.

These acknowledgments describe research contributions. The author, Tyler Mills, takes sole responsibility for the manuscript. AI systems have no authorship or signatory role. Independent human specialist assessment and peer review remain outstanding.

### 9.3 Historical limitations

Relevant precedents include classical proximate orders, Azarin's dilation limits, Fryntov's homogeneous limits and Eremenko and Fryntov's averaging argument for a circular maximum inequality.

Yoshida's 2013 dissertation restates Cardon's product criterion in Theorem 61 (p. 26, equation (2.19)). It requires a nonzero real entire function equal to a Gaussian factor times an entire function of genus zero or one. In Section 2.5, Theorem 71 (pp. 30–33) removes the growth restrictions from the sufficient direction of Theorem 62 (p. 26). The complex Laguerre inequality in (2.20) and (2.30) tests the individual function through the vertical variation of its squared modulus.

The mixed case of Theorem 1.1 requires coefficientwise nonnegativity of one fixed product at unequal imaginary scales. The cited results do not directly establish this unrestricted characterization. Possible indirect deductions remain open.

The Solved Conjectures Project credits Cinna Davis and GPT-6.2 Astra at project level. Its public counterexample to the broader conjecture in Section 1.2 appears in an unrefereed note. The proof here is independent of that example. No claim of originality or priority is made.

### References

The references other than Yoshida still await final checks against primary sources.

**Azarin, V. S.** On the asymptotic behavior of subharmonic functions of finite order. Mathematics of the USSR-Sbornik 36 (1980), 135–154.

**Cardon, D. A.** Extended Laguerre inequalities and a criterion for real zeros. Progress in Analysis and Its Applications, World Scientific (2010), 143–149. See Theorem 2.1.

**Csordas, G. and Varga, R. S.** Necessary and sufficient conditions and the Riemann hypothesis. Advances in Applied Mathematics 11 (1990), 328–357.

**Csordas, G. and Vishnyakova, A.** The generalized Laguerre inequalities and functions in the Laguerre–Pólya class. Central European Journal of Mathematics 11 (2013), 1643–1650. See Theorems 2.3 and 3.5 and Conjecture 3.6.

**Eremenko, A. and Fryntov, A.** Remarks on the Obrechkoff inequality. Proceedings of the American Mathematical Society 144 (2016), 703–707.

**Fryntov, A.** Operators preserving subharmonicity and some problems of classical complex analysis. Doctor of Sciences dissertation, B. Verkin Institute for Low Temperature Physics and Engineering, Kharkiv (1995).

**Jensen, J. L. W. V.** Recherches sur la théorie des équations. Acta Mathematica 36 (1913), 181–195.

**Patrick, M. L.** Extensions of inequalities of the Laguerre and Turán type. Pacific Journal of Mathematics 44 (1973), 675–682.

**Solved Conjectures Project.** Csordas–Vishnyakova conjecture: proof (2026). Unrefereed note. https://itsdavis.com/solved-conjectures/results/csordas-vishnyakova/proof/

**Yoshida, Rintaro.** Linear and non-linear operators, and the distribution of zeros of entire functions. PhD dissertation, University of Hawai‘i at Mānoa, August 2013. MR3211404. https://hdl.handle.net/10125/29455

> This manuscript is licensed by Tyler Mills under Creative Commons Attribution 4.0 International (CC BY 4.0). Third-party materials retain their own terms. https://creativecommons.org/licenses/by/4.0/
