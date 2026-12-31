import InfiniteFamilies.LocalInterpolation
import InfiniteFamilies.LocalChoices

/-!
Exact bounded local costs and the pointwise closure of all local costs.
The global curve, the spectrum and all four topological data are fixed.
-/

namespace InfiniteFamilies

open Filter Topology

variable {X : Set Branch} {L J P : Set (Set ℕ)} {S : Set ℕ} {w v u : ℕ → ℕ}

/-- A local cost is unbounded precisely when the prescribed tail-link
family is nonempty. This also applies to the empty large-limit space. -/
theorem localChoice_unbounded_iff (h : u ∈ localChoices S w X L J P) :
    (¬ ∃ B, ∀ i, u i ≤ B) ↔ L.Nonempty := by
  obtain ⟨K, hk, _, rfl, _, _, ht⟩ := h
  exact (tailLinks_nonempty_iff_unbounded ((global_budget_iff _ _ _).mp hk).2.1.univ ht).symm

/-- Raise an attained local cost below w, either to a bounded curve
or on a finite initial interval of budgets. -/
theorem localChoice_lift (hv : v ∈ localChoices S w X L J P) (hu : Monotone u)
    (le : v ≤ u) (uw : u ≤ w)
    (tail : (∃ B, ∀ i, u i ≤ B) ∨ ∃ n, ∀ r ≥ n, u r = v r) :
    u ∈ localChoices S w X L J P := by
  obtain ⟨K, hk, hx, hl, hj, hp, ht⟩ := hv
  obtain ⟨hS, pres, _⟩ := (global_budget_iff _ _ _).mp hk
  obtain ⟨A, ha, _, hb, tl, sj, cp, lim⟩ :=
    ((boundedLift_iff hS pres ht).mpr ⟨hu, le, tail⟩).realize hk uw
  exact ⟨A, ha, lim.trans hx, tl.trans hl, sj.trans hj, cp.trans hp, hb⟩

/-- With no tail links, a compatible global cost u below w can be
realized exactly at the center if and only if u is bounded. -/
theorem LimitsCompatible.local_iff_of_empty_tail (h : LimitsCompatible S w X L J P)
    (empty : L = ∅) (u : ℕ → ℕ) :
    u ∈ localChoices S w X L J P ↔
      LimitsCompatible S u X L J P ∧ u ≤ w ∧ ∃ B, ∀ i, u i ≤ B := by
  constructor
  · intro mem
    obtain ⟨cu, le⟩ := localChoice_compatible h.1 mem
    refine ⟨cu, le, of_not_not fun unb => ?_⟩
    exact Set.not_nonempty_empty (empty ▸ (localChoice_unbounded_iff mem).mp unb)
  · rintro ⟨cu, le, bd⟩
    obtain ⟨t, ht, tu⟩ := h.local_below cu le
    have mono := ((global_budget_iff _ _ _).mp cu.2.2.2.1).2.2.1
    exact localChoice_lift ht mono tu le (Or.inl bd)

/-- In the degenerate empty-limit case every positive bounded
nondecreasing cost below the given global curve occurs. -/
theorem localChoices_empty_iff (hS : S.Infinite) (hw : Monotone w)
    (pos : ∀ i, 0 < w i) (u : ℕ → ℕ) :
    u ∈ localChoices S w ∅ ∅ ∅ ∅ ↔
      Monotone u ∧ (∀ i, 0 < u i) ∧ u ≤ w ∧ ∃ B, ∀ i, u i ≤ B := by
  constructor
  · intro mem
    have bd : ∃ B, ∀ i, u i ≤ B := of_not_not fun unb =>
      Set.not_nonempty_empty ((localChoice_unbounded_iff mem).mp unb)
    obtain ⟨K, hk, _, _, _, _, ht⟩ := mem
    obtain ⟨_, hp, _, _, t, hb, le⟩ := (global_budget_iff _ _ _).mp hk
    obtain ⟨mon, p⟩ := ht.monotone_pos hp.univ
    have eq := (exists_unique_failure_budget hp.univ).unique ht hb
    exact ⟨mon, p, eq.symm ▸ le, bd⟩
  · rintro ⟨mon, p, le, bd⟩
    obtain ⟨K, hk, hx, hl, hj, hp⟩ := global_budget_empty_limits hS mon p
    obtain ⟨_, pres, _, _, t, ht, tu⟩ := (global_budget_iff _ _ _).mp hk
    have gw := (global_budget_iff S K w).mpr ⟨hS, pres, hw, pos, t, ht, tu.trans le⟩
    exact localChoice_lift ⟨K, gw, hx, hl, hj, hp, ht⟩ mon tu le (Or.inl bd)

/-- Every nondecreasing curve in the pointwise interval from the
intrinsic lower bound to w is realized on each finite initial interval. -/
theorem LimitsCompatible.interpolate_prefix (h : LimitsCompatible S w X L J P)
    (hv : BudgetMatches (failureEdges (layerDown X)) v)
    (hu : Monotone u) (vu : v ≤ u) (uw : u ≤ w) (N : ℕ) :
    ∃ q ∈ localChoices S w X L J P, ∀ i ≤ N, q i = u i := by
  obtain ⟨t, ht, fixed⟩ := h.local_prefix hv N
  obtain ⟨ct, tw⟩ := localChoice_compatible h.1 ht
  have mt := ((h.changeBudget hv t).mp ct).1
  let q (i : ℕ) := max (t i) (u (min i N))
  have mono : Monotone q := mt.max fun _ _ le => hu (min_le_min_right _ le)
  have qw : q ≤ w := fun i => max_le (tw i) ((hu (min_le_left i N)).trans (uw i))
  refine ⟨q, localChoice_lift ht mono (fun _ => le_max_left _ _) qw ?_, ?_⟩
  · by_cases bd : ∃ B, ∀ i, t i ≤ B
    · obtain ⟨B, hb⟩ := bd
      exact Or.inl ⟨max B (u N), fun i => max_le_max (hb i) (hu (min_le_right i N))⟩
    obtain ⟨n, hn⟩ := not_forall.mp (show ¬ ∀ i, t i ≤ u N from fun h => bd ⟨_, h⟩)
    exact Or.inr ⟨n, fun i hi => max_eq_left
      ((hu (min_le_right i N)).trans ((le_of_not_ge hn).trans (mt hi)))⟩
  · intro i hi
    exact max_eq_right (show t i ≤ u (min i N) by rw [fixed i hi, min_eq_left hi]; exact vu i)
      |>.trans (congrArg u (min_eq_left hi))

/-- The closure has no additional asymptotic restrictions, even though
actual local costs can have mandatory growth or boundedness. -/
theorem LimitsCompatible.closure_localChoices (h : LimitsCompatible S w X L J P)
    (hv : BudgetMatches (failureEdges (layerDown X)) v) :
    closure (localChoices S w X L J P) =
      {u : ℕ → ℕ | Monotone u ∧ v ≤ u ∧ u ≤ w} := by
  apply Set.Subset.antisymm
  · have closed : IsClosed {u : ℕ → ℕ | Monotone u ∧ v ≤ u ∧ u ≤ w} :=
      isClosed_monotone.inter (isClosed_Ici.inter isClosed_Iic)
    apply closure_minimal _ closed
    intro u mem
    obtain ⟨cu, le⟩ := localChoice_compatible h.1 mem
    obtain ⟨mon, vu, _⟩ := (h.changeBudget hv u).mp cu
    exact ⟨mon, vu, le⟩
  · rintro u ⟨mon, vu, uw⟩
    choose q mem fixed using h.interpolate_prefix hv mon vu uw
    have lim : Tendsto q atTop (𝓝 u) := tendsto_pi_nhds.mpr fun i =>
      tendsto_nhds_of_eventually_eq ((eventually_ge_atTop i).mono fun n hn => fixed n i hn)
    exact mem_closure_of_tendsto lim (Eventually.of_forall mem)

end InfiniteFamilies
