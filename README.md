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

## Proof idea and verification

Tree branches encode intersection sizes. Transversals of minimal nonfaces control deletion costs.

See earlier work on [exact spectra via trees](https://mathoverflow.net/questions/312983/cardinality-of-families-of-subsets-of-mathbbn-whose-intersections-are-finit) and [strong derivatives](https://arxiv.org/pdf/math/9706209#page=10).

With [elan](https://lean-lang.org/install/) installed, run the following from the repository root.

```sh
lake exe cache get
lake build
lake env lean MainResults.lean
lake env lean --trust=0 Audit.lean
```

[Statement index](MainResults.lean) · [Axiom audit](Audit.lean) · [CI](.github/workflows/ci.yml)
