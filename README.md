# Intersection spectra of almost disjoint families in Lean 4

Which intersection sizes and recognition costs can occur together?

A [model](InfiniteFamilies/Classification.lean#L17) embeds Cantor space as a closed family of infinite subsets of $\mathbb N$. Distinct members intersect finitely. The spectrum $S$ records **all** intersection sizes of distinct pairs.

Take the cylinder of sequences starting with zero. Enumerate the labels of one member inside it without repetition. A finite index set is a **face** of $K$ if some member outside the cylinder contains all the corresponding labels.

Both costs take the worst case over deletions of at most $r$ items.

- **Local cost** $v_K(r)$ — delete indices, then minimize the size of a finite nonface disjoint from the deletion.
- **Global cost** $w(r)$ — delete labels anywhere, then minimize the longest conjunction in a finite positive DNF recognizing the cylinder. The formula may depend on the deletion.

## Two results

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

## Changing the spectrum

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
