import InfiniteFamilies.JointLimits

/-!
Budget choices with all other targets fixed. The local budget of the
hereditary closure of X is the greatest lower bound in pointwise order.
Any finite prefix of that bound is attainable, even when no least curve
exists. The two growth constraints decide attainment of the whole bound.
-/

namespace InfiniteFamilies

variable {S : Set ℕ} {X : Set Branch} {L J P : Set (Set ℕ)} {w v u : ℕ → ℕ}

/-- Changing only the budget leaves two possible growth conditions in
addition to monotonicity and domination of the local budget. -/
theorem LimitsCompatible.changeBudget (h : LimitsCompatible S w X L J P)
    (hv : BudgetMatches (failureEdges (layerDown X)) v) (u : ℕ → ℕ) :
    LimitsCompatible S u X L J P ↔ Monotone u ∧ v ≤ u ∧
      (L.Nonempty → ¬ ∃ M, ∀ i, u i ≤ M) ∧ (J.Nonempty → ∃ r, 2 ≤ u r) := by
  obtain ⟨hn, hc, size, hg, lt, jt, pt, lj, jp, tl, sj, cp, _, _⟩ := h
  obtain ⟨hS, hp, _⟩ := (global_budget_iff _ _ _).mp hg
  constructor
  · rintro ⟨_, _, _, gu, _, _, _, _, _, _, _, _, unb, two⟩
    obtain ⟨_, _, mono, _, a, ha, le⟩ := (global_budget_iff _ _ _).mp gu
    have eq := (exists_unique_failure_budget hp.univ).unique hv ha
    exact ⟨mono, eq.symm ▸ le, unb, two⟩
  · rintro ⟨mono, le, unb, two⟩
    have pos := (hv.monotone_pos hp.univ).2
    have gu := (global_budget_iff S (layerDown X) u).mpr
      ⟨hS, hp, mono, fun i => (pos i).trans_le (le i), v, hv, le⟩
    exact ⟨hn, hc, size, gu, lt, jt, pt, lj, jp, tl, sj, cp, unb, two⟩

/-- A nondecreasing majorant of the local budget has every finite prefix
realized. The explicit extension has an unbounded tail. -/
theorem LimitsCompatible.extendBudget (h : LimitsCompatible S w X L J P)
    (hv : BudgetMatches (failureEdges (layerDown X)) v) (hu : Monotone u)
    (hle : v ≤ u) (N : ℕ) :
    ∃ q, LimitsCompatible S q X L J P ∧ ∀ i ≤ N, q i = u i := by
  let q (i : ℕ) := max (u i) (i - N)
  have mono : Monotone q := hu.max fun _ _ le => Nat.sub_le_sub_right le N
  have le : v ≤ q := fun i => (hle i).trans (le_max_left _ _)
  refine ⟨q, (h.changeBudget hv q).mpr ⟨mono, le, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨M, bound⟩
    have bad := bound (M+N+1)
    unfold q at bad
    omega
  · exact fun _ => ⟨N+2, by unfold q; omega⟩
  · intro i hi
    simp [q, Nat.sub_eq_zero_of_le hi]

/-- Any chosen prefix of the current curve can be lowered to the local
bound, leaving the remainder of the current curve unchanged. -/
theorem LimitsCompatible.lowerBudget (h : LimitsCompatible S w X L J P)
    (hv : BudgetMatches (failureEdges (layerDown X)) v) (N : ℕ) :
    ∃ u, LimitsCompatible S u X L J P ∧ u ≤ w ∧
      (∀ i ≤ N, u i = v i) ∧ ∀ i, N < i → u i = w i := by
  obtain ⟨hw, vw, unb, two⟩ := (h.changeBudget hv w).mp h
  have hp := ((global_budget_iff _ _ _).mp h.2.2.2.1).2.1
  have mono := (hv.monotone_pos hp.univ).1
  let u (i : ℕ) := if i ≤ N then v i else w i
  have left (i) (hi : i ≤ N) : u i = v i := by simp [u, hi]
  have right (i) (hi : N < i) : u i = w i := by simp [u, hi.not_ge]
  have vu : v ≤ u := fun i => by unfold u; split; exact le_rfl; exact vw i
  have uw : u ≤ w := fun i => by unfold u; split; exact vw i; exact le_rfl
  have hu : Monotone u := by
    intro i j hij
    rcases le_or_gt i N with small | large
    · rw [left i small]
      exact (mono hij).trans (vu j)
    · rw [right i large, right j (large.trans_le hij)]
      exact hw hij
  have late (i : ℕ) : w i ≤ u (max i (N+1)) := by
    rw [right _ ((Nat.lt_succ_self _).trans_le (le_max_right _ _))]
    exact hw (le_max_left _ _)
  refine ⟨u, (h.changeBudget hv u).mpr ⟨hu, vu, ?_, ?_⟩, uw, left, right⟩
  · rintro hl ⟨M, bound⟩
    exact unb hl ⟨M, fun i => (late i).trans (bound _)⟩
  · intro hj
    obtain ⟨i, big⟩ := two hj
    exact ⟨_, big.trans (late i)⟩

theorem LimitsCompatible.budgetPrefix (h : LimitsCompatible S w X L J P)
    (hv : BudgetMatches (failureEdges (layerDown X)) v) (N : ℕ) :
    ∃ u, LimitsCompatible S u X L J P ∧ ∀ i ≤ N, u i = v i := by
  obtain ⟨u, hu, _, eq, _⟩ := h.lowerBudget hv N
  exact ⟨u, hu, eq⟩

theorem LimitsCompatible.budget_isGLB (h : LimitsCompatible S w X L J P)
    (hv : BudgetMatches (failureEdges (layerDown X)) v) :
    IsGLB {u | LimitsCompatible S u X L J P} v := by
  refine ⟨fun u hu => ((h.changeBudget hv u).mp hu).2.1, ?_⟩
  intro a ha i
  obtain ⟨u, hu, eq⟩ := h.budgetPrefix hv i
  exact (ha hu i).trans (eq _ le_rfl).le

/-- A compatible curve strictly above the bound is never minimal. -/
theorem LimitsCompatible.smallerBudget (h : LimitsCompatible S w X L J P)
    (hv : BudgetMatches (failureEdges (layerDown X)) v) (ne : w ≠ v) :
    ∃ u, LimitsCompatible S u X L J P ∧ u < w := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
  obtain ⟨u, hu, le, eq, _⟩ := h.lowerBudget hv i
  exact ⟨u, hu, lt_of_le_of_ne le fun e => hi ((congrFun e i).symm.trans (eq i le_rfl))⟩

theorem LimitsCompatible.isLeast_budget_iff (h : LimitsCompatible S w X L J P)
    (hv : BudgetMatches (failureEdges (layerDown X)) v) (u : ℕ → ℕ) :
    IsLeast {q | LimitsCompatible S q X L J P} u ↔ u = v ∧
      (L.Nonempty → ¬ ∃ M, ∀ i, v i ≤ M) ∧ (J.Nonempty → ∃ r, 2 ≤ v r) := by
  have glb := h.budget_isGLB hv
  constructor
  · intro least
    obtain rfl := least.isGLB.unique glb
    exact ⟨rfl, ((h.changeBudget hv _).mp least.1).2.2⟩
  · rintro ⟨rfl, conditions⟩
    have hp := ((global_budget_iff _ _ _).mp h.2.2.2.1).2.1
    exact ⟨(h.changeBudget hv _).mpr ⟨(hv.monotone_pos hp.univ).1, le_rfl, conditions⟩,
      glb.1⟩

theorem LimitsCompatible.exists_least_budget_iff (h : LimitsCompatible S w X L J P)
    (hv : BudgetMatches (failureEdges (layerDown X)) v) :
    (∃ u, IsLeast {q | LimitsCompatible S q X L J P} u) ↔
      (L.Nonempty → ¬ ∃ M, ∀ i, v i ≤ M) ∧ (J.Nonempty → ∃ r, 2 ≤ v r) := by
  simp only [h.isLeast_budget_iff hv, exists_eq_left]

end InfiniteFamilies
