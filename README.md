# Extreme points, combinatorial Banach spaces, analytic P-ideals and intersection spectra in Lean 4

## Extreme points of bounded sequence balls

For a real normed space $X$, let $B_X$ be its closed unit ball and $E_X$ the set of extreme points of $B_X$. Write $H_X$ for the norm-closed convex hull of $E_X$. Put $Y=\ell_\infty(\mathbb N,X)$ and write $\ell_\infty$ for the scalar space.

**[A copy of ℓ∞ detecting the inradius](InfiniteFamilies/WorstDirections.lean#L37).** If $X\ne 0$ and $E_X\ne\varnothing$, there is an $\alpha\in[0,1]$ such that, for all $\rho\ge 0$,

$$
\rho B_Y\subseteq H_Y \quad\Longleftrightarrow\quad \rho\le\alpha.
$$

One can choose a linear isometry $T\colon \ell_\infty\to Y$ and a norm-one linear map $Q\colon Y\to\ell_\infty$ with $QT=I$ and $Q(H_Y)=\alpha B_{\ell_\infty}$. For every $a\in\ell_\infty$,

$$
\min_{y\in H_Y}\lVert Ta-y\rVert=\max\{0,\lVert a\rVert-\alpha\}.
$$

**[Prescribing the inradius near c₀](InfiniteFamilies/PairTypeV.lean#L13).** For every $\alpha\in[0,1]$ and $\eta>0$ there is a separable real Banach space $X$ with the [inradius and maps above](InfiniteFamilies/SequenceProfile.lean#L14), and an isomorphism $A\colon X\to c_0$ with $\lVert A\rVert\lVert A^{-1}\rVert<1+\eta$. The same $X$ satisfies all of the following.

- $H_X=B_X$ and $E_X$ is [countably infinite, weakly closed and weakly discrete](InfiniteFamilies/PairJoint.lean#L54).
- $X$ is [polyhedral](InfiniteFamilies/PairPolytopes.lean#L55) and satisfies [property (V)](InfiniteFamilies/PairGap.lean#L16). For each unit vector $x$ there is an $r_x<1$ such that $f(x)\le r_x$ for every $f\in E_{X^*}$ with $f(x)\ne 1$.

In particular, at $\alpha=0$ the extreme points generate the ball of $X$ by closed convex hull, yet $H_Y$ contains no centered ball of positive radius.

**[Extreme point coefficients in the same space](InfiniteFamilies/PairJoint.lean#L48).** For $x\in B_X$ let $\lambda(x)$ be the [supremum](InfiniteFamilies/PairCoefficient.lean#L16) of the set consisting of $0$ and all weights $s\in[0,1]$ with $\lVert x-se\rVert\le 1-s$ for some $e\in E_X$. The restriction of $\lambda$ to the unit sphere is continuous. If $\lambda(x)>1/2$, the supremum is attained. Yet [arbitrarily close to the origin](InfiniteFamilies/PairHalfSpectrum.lean#L40) there are points with $\lambda(x)=1/2$ for which this weight is unattainable.

There is a [segment](InfiniteFamilies/PairSegmentSpectrum.lean#L11) $x_t=te+(1-t)v$ on the sphere, with $e\in E_X$, such that for $0\le t\le 1$,

$$
\lambda(x_t)=t,\qquad \lim_{r\uparrow 1}\lambda(rx_t)=\max\{t,(1-t)/2\}.
$$

For example, at $t=1/4$ the radial limit is $3/8$. Thus continuity on the sphere can coexist with discontinuity relative to the ball.

**Idea.** For $\rho B_Y\subseteq H_Y$, the [key condition](InfiniteFamilies/SequenceDepth.lean#L47) is that for each $\varepsilon>0$ a single $n$ works for all $x\in\rho B_X$, approximating each within $\varepsilon$ by an average of $2^n$ points of $E_X$. Repeating obstructions to uniform approximation gives the isometry. To prescribe the radius, use finite blocks with [color quotas](InfiniteFamilies/ColorPacking.lean#L51) and a [norm coupling ordered pairs of blocks](InfiniteFamilies/PairNorm.lean#L11).

**[A sufficient condition for Baire class one](InfiniteFamilies/PairBaire.lean#L52).** In any real normed space $V$, let $D$ be a nonempty family of linear functionals with $\sup_{f\in D}f(x)=\lVert x\rVert$ for every $x$. At each $e\in E_V$ assume that the values $f(e)<1$ for $f\in D$ have a common upper bound strictly below one, which may depend on $e$. Then on $B_V$ the same coefficient $\lambda$ is the pointwise limit of a nondecreasing sequence of functions $F_n$ with Lipschitz constants at most $n$.

See [Argyros on the full-ball case](https://mathoverflow.net/questions/484886/unit-ball-as-norm-closure-of-the-convex-hull-of-extreme-points-in-ell-inftyx), [De Bernardi, Lemma 2.11 and Corollary 6.5](https://arxiv.org/pdf/2303.10023) and [Aron and Lohman, §4, Question 4](https://msp.org/pjm/1987/127-2/pjm-v127-n2-p01-s.pdf#page=24). The Baire class result uses the stated gap hypothesis.

## Two counterexamples for duals of combinatorial Banach spaces

We use the numbering in [*The ZOO of combinatorial Banach spaces*, §6 (arXiv v1)](https://arxiv.org/html/2404.01733v1#S6). For a hereditary family $\mathcal F$ of finite sets covering $\mathbb N$, let $X_{\mathcal F}$ be the completion of real $c_{00}$ in the norm $\sup_{s\in\mathcal F}\sum_{i\in s}|x_i|$. We use the full continuous dual. Closures of families are in $2^{\mathbb N}$ and closures in the dual are in operator norm.

### Question 6.1 · Closed span, closed convex hull and the $\lambda$-property

Let $W$ consist of the dual functionals with coefficients in $\{-1,0,1\}$ whose support belongs to $\overline{\mathcal F}$. For [one family](InfiniteFamilies/StarChoices.lean#L32), the functional $z(x)=\frac12\sum_i x_i$ has [norm one](InfiniteFamilies/StarBoundary.lean#L18) and [distance one](InfiniteFamilies/StarBoundary.lean#L23) from the closed linear span of $W$. Thus $z$ is in the dual unit ball and [outside both the closed linear span and the closed convex hull](InfiniteFamilies/StarBoundary.lean#L30) of $W$.

The same $z$ [admits no decomposition](InfiniteFamilies/StarLambda.lean#L22) $z=ae+(1-a)g$ with $0<a\le 1$, $e$ an extreme point of the dual unit ball and $g$ in that ball. Hence the [dual fails](InfiniteFamilies/StarLambda.lean#L37) the $\lambda$-property. We make no claim about the $\lambda$-property under an additional density hypothesis.

At level $d\ge 1$, coordinates carry labels drawn from the $d$-subsets of a $2d$-element set. Labels may repeat. Within each level the labels of a face must share a vertex. Use the designated code for each label. For each finite linear combination from $W$, one can exclude a bounded number of vertices per level so that the combination vanishes on the chosen coordinates whose labels avoid those vertices.

### Question 6.2 · A compact family whose dual is not $\ell_1$-saturated

[There exists a compact hereditary cover](InfiniteFamilies/PrimalSaturation.lean#L64) for which $X_{\mathcal F}$ is $c_0$-saturated and admits a bounded linear surjection onto $\ell_2$. Its dual contains a closed subspace isomorphic to $\ell_2$ and is not $\ell_1$-saturated. For each $i$, the sizes of faces containing $i$ are bounded. The $\omega$-th Cantor–Bendixson derivative of $\mathcal F$ is $\{\varnothing\}$.

The [second family](InfiniteFamilies/HistoryFaces.lean#L76) uses subsets of finite histories with size bounds determined by the levels of their members, together with all singletons. Averaging over histories gives a [two-sided estimate](InfiniteFamilies/HistoryCounterexample.lean#L14) for the embedding of $\ell_2$ into the dual.

## A negative answer to Problem 4.3 on single-weight representations

Borodulin-Nadzieja and Farkas ask in [*Analytic P-ideals and Banach spaces*, Problem 4.3](https://arxiv.org/pdf/1905.13484v1#page=9) whether every nonpathological analytic P-ideal has a [single-weight representation](InfiniteFamilies/SingleWeightFailure.lean#L20). Such a representation uses a cover $\mathcal F$ of $\mathbb N$ by finite sets and one sequence of positive real weights $\tau_i$. For every $A\subseteq\mathbb N$ it requires

$$
A\in I \iff \lim_{N\to\infty}\sup_{t\in\mathcal F}
\sum_{\substack{i\in A\cap t\\ i\ge N}}\tau_i=0.
$$

The supremum may be infinite.

**[Counterexample](InfiniteFamilies/HarmonicCrossing.lean#L53) · `harmonic_counterexample`**

Let $Z$ be the ideal of sets of natural density zero and $J_w=\{A\mid \sum_{i\in A}w_i<\infty\}$. Set $w_0=1$ and

$$
w_i=\frac{1}{2^j(j+1)}\qquad (2^j\le i<2^{j+1},\ j\ge0).
$$

Then $Z\cap J_w$ is a [nonpathological](InfiniteFamilies/MeasureExhaustion.lean#L17) [analytic P-ideal](InfiniteFamilies/ExhaustiveIdeal.lean#L16) with **no such representation**. Each dyadic block has total weight $1/(j+1)$. These totals tend to zero but their sum diverges.

[Lean statement of the negative answer](InfiniteFamilies/HarmonicCrossing.lean#L67) · `problem_4_3`

## Density zero and copies of $c_0$

For a hereditary cover $\mathcal G$ of $\mathbb N$ by finite sets, complete the finitely supported real sequences in the norm $\sup_{t\in\mathcal G}\sum_{i\in t}|x_i|$. Write $\mathcal H(\mathcal G,\neg c_0)$ for the sets $A$ whose closed coordinate span contains no isomorphic copy of $c_0$.

**[Classification](InfiniteFamilies/MonotoneIntersection.lean#L78) · `crossing_iff_lower_bound`**

For every nonnegative nonincreasing $w$ with $\sum_i w_i=\infty$,

$$
Z\cap J_w=\mathcal H(\mathcal G,\neg c_0)\ \text{for some }\mathcal G
\iff \exists c>0\;\exists N\;\forall n\ge N,\quad n w_n\ge c.
$$

**Proof idea.** A single-weight representation [yields](InfiniteFamilies/SingleWeightFailure.lean#L40) a coordinate representation, possibly with a different cover. For $Z\cap J_w$, compactness and uniform estimates on finite sets then force the lower bound. Our example violates it at $n=2^j$. This treats a special case of [Question 6.8 in *The ZOO of combinatorial Banach spaces*](https://arxiv.org/html/2404.01733v1).

## Intersection spectra of almost disjoint families

Which intersection sizes and recognition costs can occur together?

A [model](InfiniteFamilies/Classification.lean#L17) embeds Cantor space as a closed family of infinite subsets of $\mathbb N$. Distinct members intersect finitely. The spectrum $S$ records **all** intersection sizes of distinct pairs.

Take the cylinder of sequences starting with zero. Enumerate the labels of one member inside it without repetition. A finite index set is a **face** of $K$ if some member outside the cylinder contains all the corresponding labels.

Both costs take the worst case over deletions of at most $r$ items.

- **Local cost** $v_K(r)$ — delete indices, then minimize the size of a finite nonface disjoint from the deletion.
- **Global cost** $w(r)$ — delete labels anywhere, then minimize the longest conjunction in a finite positive DNF recognizing the cylinder. The formula may depend on the deletion.

### Joint realization and local interpolation

**[Joint realization](InfiniteFamilies/JointLimits.lean#L173) · `joint_limits_iff`**

We characterize when one model realizes $S,w$ and four prescribed objects on the same coordinates. The family $K$ may vary.

| Object | Definition |
|---|---|
| $X$ | Intersection over $n$ of the closures of maximal faces of size at least $n$ |
| $L$ | Faces to which, for each $k$, every sufficiently late set of at most $k$ indices can be added |
| $J,P$ | Faces surviving every finite iteration of the strong and ordinary Cantor–Bendixson derivatives, respectively |

For nonempty $X$ the [exact conditions](InfiniteFamilies/JointLimits.lean#L22) include $L\subseteq J\subseteq P$. A nonempty $J$ forces $w$ to reach at least two, and a nonempty $L$ forces $w$ to be unbounded.
For empty $X$ we need exactly $L=J=P=\varnothing$, infinite $S$ and positive nondecreasing $w$.

**[Local interpolation](InfiniteFamilies/LocalInterpolation.lean#L141) · `boundedLift_iff`**

Fix a realizable pair $(S,K)$ and a nondecreasing $u\ge v_K$. Can we [extend](InfiniteFamilies/LocalInterpolation.lean#L19) $K$ at the same spectrum to attain local cost $u$, with a uniform bound on the sizes of **new** faces?

**Yes if and only if** $u$ is bounded or eventually agrees with $v_K$. The model may change.

### Changing the spectrum

Fix an infinite target spectrum $S\subseteq\mathbb N$ and $d\in\mathbb N$. Let $K$ range over nonempty compact hereditary families of finite subsets of $\mathbb N$. Take the closure in Cantor space of the maximal faces of $K$ of size **strictly greater** than $d$. Require every support in this closure to have size in $S$.

We seek $H\supseteq K$ realizable with spectrum exactly $S$, preserving the local cost curve and all four objects $X,L,J,P$ on the original coordinates.

**[Sharp bound on new faces](InfiniteFamilies/SharpSpectrum.lean#L123) · `uniformSpectrumExtension_iff`**

Fix a positive nondecreasing local cost curve $v\colon\mathbb N\to\mathbb N$ and restrict to $v_K=v$. Enumerate $S$ and $S\cup\{0\}$ in increasing order as $(s_i)$ and $(t_i)$, starting at index zero. Choose $a$ as follows.

- If $v$ never exceeds $d+1$, take $a=s_d$.
- If $v$ exceeds $d+1$ and also takes a value in $[2,d+1]$, take $a=t_d$.
- Otherwise take $a=0$.

The [least uniform bound](InfiniteFamilies/SharpSpectrum.lean#L17) $B(S,v,d)$ on new face sizes is $a$ if $a>d$, and zero otherwise. The same bound works for every eligible $K$ with $v_K=v$.

**[Optimal norm comparison](InfiniteFamilies/SpectrumNorm.lean#L111) · `spectrumNormBound_iff`**

Now range over all eligible $K$ containing every singleton and having unbounded local cost. For each $n$, choose such an $H$ at bound $B(S,v_K,d)$ agreeing with $K$ on all subsets of the first $n$ indices. The choice may depend on $K,n$.

For finite $D\subseteq\mathbb N$ and weights $x\colon\mathbb N\to\mathbb R$, write $\lVert x\rVert_{K,D}=\sup_{A\in K}\sum_{i\in A\cap D}|x_i|$. The [least uniform factor](InfiniteFamilies/SpectrumNorm.lean#L88) $C\ge1$ for which $H$ can be chosen to satisfy

$$
\lVert x\rVert_{K,D}\le\lVert x\rVert_{H,D}\le C\lVert x\rVert_{K,D}
$$

simultaneously for all $D,x$ is **1** if every integer from $1$ through $d$ belongs to $S$, and **2** otherwise.

## Proof idea and verification

Tree branches encode intersection sizes. Transversals of minimal nonfaces control deletion costs. For the norm bound, the construction covers each face of the extension by two old faces.

See earlier work on [exact spectra via trees](https://mathoverflow.net/questions/312983/cardinality-of-families-of-subsets-of-mathbbn-whose-intersections-are-finit) and [strong derivatives](https://arxiv.org/pdf/math/9706209#page=10).

With [elan](https://lean-lang.org/install/) installed, run the following from the repository root.

```sh
lake exe cache get
lake build
lake env lean MainResults.lean
lake env lean --trust=0 Audit.lean
```

[Statement index](MainResults.lean) · [Axiom audit](Audit.lean) · [CI](.github/workflows/ci.yml)
