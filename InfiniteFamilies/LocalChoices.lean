import InfiniteFamilies.BudgetChoices

/-!
Keep all six data fixed, including the global cost, and vary only the
curve determined by the center. Its attainable values are coinitial
among compatible curves. This does not assert that all intermediate
curves occur as local costs.
-/

namespace InfiniteFamilies

variable {S : Set ℕ} {w v u : ℕ → ℕ} {X : Set Branch} {L J P : Set (Set ℕ)}

/-- Exact local costs among models with the prescribed global budget. -/
def localChoices (S : Set ℕ) (w : ℕ → ℕ) (X : Set Branch)
    (L J P : Set (Set ℕ)) : Set (ℕ → ℕ) :=
  {u | ∃ K, GlobalBudget S K w ∧ largeLimits K = X ∧ tailLinks K = L ∧
    strongOmega K = J ∧ cbOmega K = P ∧ BudgetMatches (failureEdges K) u}

/-- Every exact local value can serve as a global value on its own. -/
theorem localChoice_compatible (hne : X.Nonempty) (hu : u ∈ localChoices S w X L J P) :
    LimitsCompatible S u X L J P ∧ u ≤ w := by
  obtain ⟨K, hk, hx, ht, hs, hc, hb⟩ := hu
  obtain ⟨hS, hp, _, _, t, hv, le⟩ := (global_budget_iff _ _ _).mp hk
  have eq : u = t := (exists_unique_failure_budget hp.univ).unique hb hv
  obtain ⟨hm, pos⟩ := hb.monotone_pos hp.univ
  have h := (global_budget_iff _ _ _).mpr ⟨hS, hp, hm, pos, u, hb, le_rfl⟩
  have new := limitsCompatible_of_global h (hx.symm ▸ hne)
  rw [hx, ht, hs, hc] at new
  exact ⟨new, eq.symm ▸ le⟩

/-- A smaller feasible global budget gives a (possibly even cheaper)
center. Restore the original global cost by the anchored construction. -/
theorem LimitsCompatible.local_below (h : LimitsCompatible S w X L J P)
    (hu : LimitsCompatible S u X L J P) (le : u ≤ w) :
    ∃ t ∈ localChoices S w X L J P, t ≤ u := by
  obtain ⟨K, hk, hx, ht, hs, hc⟩ := hu.realize
  obtain ⟨hS, hp, _, _, t, hv, lt⟩ := (global_budget_iff _ _ _).mp hk
  obtain ⟨_, _, hm, pos, _⟩ := (global_budget_iff _ _ _).mp h.2.2.2.1
  have new := (global_budget_iff _ _ _).mpr ⟨hS, hp, hm, pos, t, hv, lt.trans le⟩
  exact ⟨t, ⟨K, new, hx, ht, hs, hc, hv⟩, lt⟩

/-- Pairwise pointwise minima preserve all global compatibility conditions. -/
theorem LimitsCompatible.infBudget (h : LimitsCompatible S w X L J P)
    (hu : LimitsCompatible S u X L J P) : LimitsCompatible S (w ⊓ u) X L J P := by
  obtain ⟨_, _, _, _, a, hv, _⟩ := (global_budget_iff _ _ _).mp h.2.2.2.1
  obtain ⟨mw, lw, uw, tw⟩ := (h.changeBudget hv w).mp h
  obtain ⟨mu, lu, uu, tu⟩ := (h.changeBudget hv u).mp hu
  apply (h.changeBudget hv _).mpr
  refine ⟨fun _ _ hij => inf_le_inf (mw hij) (mu hij), le_inf lw lu, ?_, ?_⟩
  · rintro hn ⟨m, hm⟩
    have hw := uw hn
    have hu' := uu hn
    push Not at hw hu'
    obtain ⟨i, hi⟩ := hw m
    obtain ⟨j, hj⟩ := hu' m
    exact (lt_min (hi.trans_le (mw (le_max_left i j)))
      (hj.trans_le (mu (le_max_right i j)))).not_ge (hm (max i j))
  · intro hn
    obtain ⟨i, hi⟩ := tw hn
    obtain ⟨j, hj⟩ := tu hn
    exact ⟨max i j, le_inf (hi.trans (mw (le_max_left i j)))
      (hj.trans (mu (le_max_right i j)))⟩

/-- Given two centers there is a third whose curve lies below both.
Pointwise minima themselves are not assumed to be local values. -/
theorem LimitsCompatible.directed_local (h : LimitsCompatible S w X L J P) :
    DirectedOn (· ≥ ·) (localChoices S w X L J P) := by
  intro u hu t ht
  obtain ⟨cu, le⟩ := localChoice_compatible h.1 hu
  obtain ⟨ct, _⟩ := localChoice_compatible h.1 ht
  obtain ⟨z, hz, lz⟩ := h.local_below (cu.infBudget ct) (inf_le_left.trans le)
  exact ⟨z, hz, lz.trans inf_le_left, lz.trans inf_le_right⟩

/-- Every finite prefix of the lower bound is attained by a single center
without changing the prescribed global curve. -/
theorem LimitsCompatible.local_prefix (h : LimitsCompatible S w X L J P)
    (hv : BudgetMatches (failureEdges (layerDown X)) v) (N : ℕ) :
    ∃ t ∈ localChoices S w X L J P, ∀ i ≤ N, t i = v i := by
  obtain ⟨u, hu, le, fixed, _⟩ := h.lowerBudget hv N
  obtain ⟨t, ht, tu⟩ := h.local_below hu le
  have vt := ((h.changeBudget hv t).mp (localChoice_compatible h.1 ht).1).2.1
  exact ⟨t, ht, fun i hi => le_antisymm ((tu i).trans (fixed i hi).le) (vt i)⟩

theorem LimitsCompatible.local_isGLB (h : LimitsCompatible S w X L J P)
    (hv : BudgetMatches (failureEdges (layerDown X)) v) :
    IsGLB (localChoices S w X L J P) v := by
  refine ⟨fun _ ht => (h.budget_isGLB hv).1 (localChoice_compatible h.1 ht).1, ?_⟩
  intro a ha i
  obtain ⟨t, ht, eq⟩ := h.local_prefix hv i
  exact (ha ht i).trans (eq _ le_rfl).le

/-- There is a minimal local value precisely when the infimum itself
is compatible. In that case every minimal value equals the least one. -/
theorem LimitsCompatible.minimal_local_iff (h : LimitsCompatible S w X L J P)
    (hv : BudgetMatches (failureEdges (layerDown X)) v) (u : ℕ → ℕ) :
    Minimal (· ∈ localChoices S w X L J P) u ↔
      u = v ∧ LimitsCompatible S v X L J P := by
  constructor
  · rintro ⟨hu, m⟩
    obtain ⟨cu, le⟩ := localChoice_compatible h.1 hu
    by_cases eq : u = v
    · exact ⟨eq, eq ▸ cu⟩
    obtain ⟨a, ha, lt⟩ := cu.smallerBudget hv eq
    obtain ⟨t, ht, ta⟩ := h.local_below ha (lt.le.trans le)
    exact (lt.not_ge ((m ht (ta.trans lt.le)).trans ta)).elim
  · rintro ⟨rfl, cu⟩
    have bound := h.local_isGLB hv
    obtain ⟨t, ht, le⟩ := h.local_below cu ((h.changeBudget hv w).mp h).2.1
    exact ⟨(le_antisymm le (bound.1 ht)) ▸ ht, fun _ hu _ => bound.1 hu⟩

end InfiniteFamilies
