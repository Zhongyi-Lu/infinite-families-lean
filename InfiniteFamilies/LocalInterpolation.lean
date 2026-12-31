import InfiniteFamilies.InterpolationChain
import InfiniteFamilies.InterpolationFill
import InfiniteFamilies.InterpolationLimits
import InfiniteFamilies.MatchShield

/-!
Exact interpolation by adding faces of uniformly bounded cardinality.
The same finite chain gives lower and upper bounds over an initial
interval of budgets. Beyond that interval, protect either large nonfaces
or a separated sequence of nonfaces disjoint from the padding set.
-/

namespace InfiniteFamilies

variable {S : Set ℕ} {K L : Set (Set ℕ)} {u v : ℕ → ℕ}

/-- A local cost realized by an extension with a uniform bound on the
cardinalities of new faces. There may be infinitely many new faces. -/
def BoundedLift (S : Set ℕ) (K : Set (Set ℕ)) (u : ℕ → ℕ) : Prop :=
  ∃ L, TracePresentation S L ∧ K ⊆ L ∧ BudgetMatches (failureEdges L) u ∧
    ∃ M : ℕ, ∀ a ∈ L, a ∉ K → a.ncard ≤ M

/-- Enforce lower bounds through n and protect upper bounds below R.
The new-face bound is independent of R, and the window is independent
of the choice of the infinite padding set P. -/
private theorem interpolation_stage (hS : S.Infinite) (hp : TracePresentation S K)
    (hv : BudgetMatches (failureEdges K) v) (hle : v ≤ u) (hu : Monotone u) (n : ℕ) :
    ∃ M : ℕ, ∀ R ≥ n, ∃ d : ℕ, ∀ P : Set ℕ, P.Infinite →
      ∃ L t, TracePresentation S L ∧ K ⊆ L ∧ BudgetMatches (failureEdges L) t ∧
        SmallExtension K L M (u n) d P ∧
        (∀ r ≤ n, u r ≤ t r) ∧ (∀ r < R, t r ≤ u r) := by
  have pos (i : ℕ) : 0 < u i := ((hv.monotone_pos hp.univ).2 i).trans_le (hle i)
  obtain ⟨M, fill⟩ := exists_interpolation_fill hS hp hu pos n
  refine ⟨M, fun R hn => ?_⟩
  obtain ⟨d, E, D, old, survive, hit⟩ := exists_interpolation_chain hp.univ hv hle hu R
  refine ⟨d, fun P inf => ?_⟩
  obtain ⟨L, hl, sub, small, keep, forced⟩ :=
    fill d E D P inf old (fun r hr => (hit r (hr.trans hn)).2.2)
  obtain ⟨t, ht, _⟩ := exists_unique_failure_budget hl.univ
  refine ⟨L, t, hl, sub, ht, small, ?_, ?_⟩
  · intro r hr
    by_contra! lt
    obtain ⟨e, size, bad, dis⟩ := (budgetMatches_le_iff_avoid hl.univ ht t).mp le_rfl
      r (D r) (hit r (hr.trans hn)).1
    exact bad (forced r hr e (size.trans_lt lt) dis)
  · intro r hr
    apply (ht r _).mp
    intro A ha
    obtain ⟨e, he, size, dis⟩ := survive r hr A ha
    exact not_hits_minimalEdges_iff.mpr ⟨e, size, dis, keep e he⟩

/-- If the original cost at r exceeds the size bound, an optimal
surviving nonface can always be enlarged to that cost and stays a nonface. -/
private theorem cost_above_bound (hp : TracePresentation S K)
    (hv : BudgetMatches (failureEdges K) v)
    {M : ℕ} (bd : ∀ a ∈ L, a ∉ K → a.ncard ≤ M)
    (ht : BudgetMatches (failureEdges L) u) {r : ℕ} (big : M < v r) : u r ≤ v r := by
  obtain ⟨_, win⟩ := exists_window_witness hp.univ hv (le_refl v) r
  apply (ht r _).mp
  intro D hd
  obtain ⟨e, card, _, bad, dis⟩ := win D hd
  refine not_hits_minimalEdges_iff.mpr ⟨e, card.le, dis, fun mem => ?_⟩
  have le := bd e mem bad
  rw [Set.ncard_coe_finset, card] at le
  exact big.not_ge le

/-- Raise finitely many values of an unbounded local cost. The bound
on all new faces is chosen before protecting the final budget window. -/
theorem boundedLift_of_eventually_eq (hS : S.Infinite) (hp : TracePresentation S K)
    (hv : BudgetMatches (failureEdges K) v) (hle : v ≤ u) (hu : Monotone u)
    (unb : ¬ ∃ M, ∀ i, u i ≤ M) (eq : ∃ n, ∀ r ≥ n, u r = v r) :
    BoundedLift S K u := by
  obtain ⟨n, eq⟩ := eq
  obtain ⟨M, stage⟩ := interpolation_stage hS hp hv hle hu n
  obtain ⟨i, big⟩ := not_forall.mp (show ¬ ∀ i, u i ≤ M from fun h => unb ⟨M, h⟩)
  obtain ⟨_, build⟩ := stage (max n i) (le_max_left _ _)
  obtain ⟨L, t, hl, sub, ht, small, lower, upper⟩ := build Set.univ Set.infinite_univ
  have bd : ∀ a ∈ L, a ∉ K → a.ncard ≤ M := fun a ha bad => (small a ha bad).1
  have vt := failure_budget_mono hp.univ hl.univ hv ht sub
  have same : t = u := by
    funext r
    apply le_antisymm
    · rcases lt_or_ge r (max n i) with hr | hr
      · exact upper r hr
      obtain ⟨hn, hi⟩ := max_le_iff.mp hr
      rw [eq r hn]
      apply cost_above_bound hp hv bd ht
      rw [← eq r hn]
      exact (lt_of_not_ge big).trans_le (hu hi)
    · rcases le_total r n with hr | hr
      · exact lower r hr
      exact (eq r hr).le.trans (vt r)
  exact ⟨L, hl, sub, same ▸ ht, M, bd⟩

/-- Raise to any bounded nondecreasing majorant. The target may differ
at infinitely many budgets, even at every budget. -/
theorem boundedLift_of_bounded (hS : S.Infinite) (hp : TracePresentation S K)
    (hv : BudgetMatches (failureEdges K) v) (hle : v ≤ u) (hu : Monotone u)
    (hb : ∃ M, ∀ i, u i ≤ M) : BoundedLift S K u := by
  obtain ⟨B, hB⟩ := hb
  have bdd : BddAbove (Set.range u) := ⟨B, by rintro _ ⟨i, rfl⟩; exact hB i⟩
  obtain ⟨n, hn⟩ := Nat.sSup_mem (Set.range_nonempty u) bdd
  have top (i : ℕ) : u i ≤ u n := hn.symm ▸ le_csSup bdd (Set.mem_range_self i)
  have flat (r : ℕ) (hr : n ≤ r) : u r = u n := le_antisymm (top r) (hu hr)
  obtain ⟨b, T, inc, blocks⟩ := separated_nonfaces hp.univ hv hle flat
  obtain ⟨M, stage⟩ := interpolation_stage hS hp hv hle hu n
  obtain ⟨d, build⟩ := stage n le_rfl
  obtain ⟨L, t, hl, sub, ht, small, lower, upper⟩ :=
    build (Set.range b) (Set.infinite_range_of_injective inc.injective)
  have safe (j : ℕ) (hj : d ≤ j) : (T j : Set ℕ) ∉ L := by
    intro mem
    obtain ⟨_, f, size, cover⟩ := small _ mem (blocks j).2.1
    have subset : T j ⊆ f := by
      intro i hi
      obtain ⟨lo, high⟩ := (blocks j).2.2 i hi
      rcases cover i hi ((hj.trans (inc.id_le j)).trans lo.le) with ⟨k, rfl⟩ | h
      · rcases le_or_gt k j with le | gt
        · exact (lo.not_ge (inc.monotone le)).elim
        exact (high.not_ge (inc.monotone gt)).elim
      · exact h
    exact size.not_ge ((blocks j).1.ge.trans (Finset.card_le_card subset))
  have same : t = u := by
    funext r
    rcases lt_or_ge r n with hr | hr
    · exact le_antisymm (upper r hr) (lower r hr.le)
    rw [flat r hr]
    refine le_antisymm ((ht r _).mp ?_) ((lower n le_rfl).trans ((ht.monotone_pos hl.univ).1 hr))
    intro D _
    obtain ⟨k, bound⟩ := D.finite_toSet.exists_le
    let j := max d k
    refine not_hits_minimalEdges_iff.mpr ⟨T j, (blocks j).1.le,
      Finset.disjoint_left.mpr ?_, safe j (le_max_left _ _)⟩
    intro i hi hD
    exact ((blocks j).2.2 i hi).1.not_ge
      ((bound i hD).trans ((le_max_right d k).trans (inc.id_le j)))
  exact ⟨L, hl, sub, same ▸ ht, M, fun a ha bad => (small a ha bad).1⟩

/-- Complete classification of lifts with uniformly bounded new faces.
A bounded target may differ forever. An unbounded target must agree
eventually with the old profile. -/
theorem boundedLift_iff (hS : S.Infinite) (hp : TracePresentation S K)
    (hv : BudgetMatches (failureEdges K) v) :
    BoundedLift S K u ↔ Monotone u ∧ v ≤ u ∧
      ((∃ B, ∀ i, u i ≤ B) ∨ ∃ n, ∀ r ≥ n, u r = v r) := by
  constructor
  · rintro ⟨L, hl, sub, ht, M, bd⟩
    have le := failure_budget_mono hp.univ hl.univ hv ht sub
    refine ⟨(ht.monotone_pos hl.univ).1, le, or_iff_not_imp_left.mpr fun unb => ?_⟩
    have eq := (bounded_extension_limits hp hl sub bd).1
    have hn := (tailLinks_nonempty_iff_unbounded hl.univ ht).mpr unb
    rw [eq, tailLinks_nonempty_iff_unbounded hp.univ hv] at hn
    obtain ⟨n, big⟩ := not_forall.mp (show ¬ ∀ i, v i ≤ M from fun h => hn ⟨M, h⟩)
    exact ⟨n, fun r hr => le_antisymm (cost_above_bound hp hv bd ht
      ((lt_of_not_ge big).trans_le ((hv.monotone_pos hp.univ).1 hr))) (le r)⟩
  · rintro ⟨hu, le, h⟩
    by_cases hb : ∃ B, ∀ i, u i ≤ B
    · exact boundedLift_of_bounded hS hp hv le hu hb
    exact boundedLift_of_eventually_eq hS hp hv le hu hb (h.resolve_left hb)

/-- Transfer the lift to a continuous model with the same spectrum and
global budget. All four topological data are preserved on the original
coordinates. The realizing model itself may change. -/
theorem BoundedLift.realize {w : ℕ → ℕ} (lift : BoundedLift S K u)
    (hw : GlobalBudget S K w) (le : u ≤ w) :
    ∃ L, GlobalBudget S L w ∧ K ⊆ L ∧ BudgetMatches (failureEdges L) u ∧
      tailLinks L = tailLinks K ∧ strongOmega L = strongOmega K ∧
      cbOmega L = cbOmega K ∧ largeLimits L = largeLimits K := by
  obtain ⟨L, hl, sub, ht, _, bound⟩ := lift
  obtain ⟨hS, hp, hm, pos, _⟩ := (global_budget_iff _ _ _).mp hw
  exact ⟨L, (global_budget_iff _ _ _).mpr ⟨hS, hl, hm, pos, u, ht, le⟩, sub, ht,
    bounded_extension_limits hp hl sub bound⟩

end InfiniteFamilies
