import InfiniteFamilies.GlobalBudget
import InfiniteFamilies.TailLink
import InfiniteFamilies.ExactOmissions

/-!
Budget comparisons for hereditary failure families and their tail links.
A common upper bound on local costs is equivalent to uniformly short
nonfaces surviving each finite deletion. The empty tail-link family
can be realized with any admissible global profile.
-/

namespace InfiniteFamilies

variable {S : Set ℕ} {K L : Set (Set ℕ)} {v u w : ℕ → ℕ}

/-- The finite nonface test for a pointwise upper bound. The reduction
itself only uses the budget law, without further compactness assumptions. -/
theorem budgetMatches_le_iff_avoid (_hp : TracePresentation Set.univ K)
    (hv : BudgetMatches (failureEdges K) v) (w : ℕ → ℕ) :
    v ≤ w ↔ ∀ r, ∀ D : Finset ℕ, D.card ≤ r →
      ∃ t : Finset ℕ, t.card ≤ w r ∧ (t : Set ℕ) ∉ K ∧ Disjoint t D := by
  constructor
  · intro h r D hd
    obtain ⟨t, ht, dis, bad⟩ := not_hits_minimalEdges_iff.mp ((hv r _).mpr (h r) D hd)
    exact ⟨t, ht, bad, dis⟩
  · intro h r
    apply (hv r _).mp
    intro D hd
    obtain ⟨t, ht, bad, dis⟩ := h r D hd
    exact not_hits_minimalEdges_iff.mpr ⟨t, ht, dis, bad⟩

/-- Enlarging a failure family can only increase the required budgets. -/
theorem failure_budget_mono (hp : TracePresentation Set.univ L)
    (hq : TracePresentation Set.univ K) (hv : BudgetMatches (failureEdges L) v)
    (hu : BudgetMatches (failureEdges K) u) (hle : L ⊆ K) : v ≤ u := by
  apply (budgetMatches_le_iff_avoid hp hv _).mpr
  intro r D hd
  obtain ⟨t, ht, bad, dis⟩ := (budgetMatches_le_iff_avoid hq hu u).mp le_rfl r D hd
  exact ⟨t, ht, fun h => bad (hle h), dis⟩

/-- A tail link exists precisely when the local costs are unbounded. -/
theorem tailLinks_nonempty_iff_unbounded (hp : TracePresentation Set.univ K)
    (hv : BudgetMatches (failureEdges K) v) :
    (tailLinks K).Nonempty ↔ ¬ ∃ M, ∀ i, v i ≤ M := by
  rw [tailLinks_nonempty_iff hp]
  refine ⟨?_, hv.finite_hits⟩
  rintro h ⟨M, bound⟩
  obtain ⟨D, hit⟩ := h M
  exact (hv D.card M).mpr (bound D.card) D le_rfl hit

/-- A single constant outside trace has local budget one. Global budget
amplification then allows any positive nondecreasing profile. -/
theorem global_budget_empty_tail (hS : S.Infinite) (hw : Monotone w)
    (hpos : ∀ i, 0 < w i) : ∃ K, GlobalBudget S K w ∧ tailLinks K = ∅ := by
  obtain ⟨n, hn⟩ := hS.nonempty
  let a := Finset.range n
  let K := Set.powerset (a : Set ℕ)
  have pres : TracePresentation S K := by
    refine ⟨fun _ => (a : Set ℕ), ?_, fun _ => a.finite_toSet, ?_, ?_⟩
    · intro i
      by_cases h : i ∈ a <;> simp [h, isClopen_empty, isClopen_univ]
    · intro _
      rw [Set.ncard_coe_finset, Finset.card_range]
      exact hn
    · exact fun s => ⟨fun h => ⟨fun _ => false, h⟩, fun ⟨_, h⟩ => h⟩
  obtain ⟨v, hv, _⟩ := exists_unique_failure_budget pres.univ
  have one : v ≤ (fun _ => 1) := by
    apply (budgetMatches_le_iff_avoid pres.univ hv _).mpr
    intro r D _
    obtain ⟨i, _, fresh⟩ := Set.infinite_univ.exists_notMem_finset (a ∪ D)
    refine ⟨{i}, le_of_eq (Finset.card_singleton _), ?_, Finset.disjoint_singleton_left.mpr
      (fun h => fresh (Finset.mem_union_right _ h))⟩
    exact fun h => fresh (Finset.mem_union_left _ (h (Finset.mem_singleton_self _)))
  refine ⟨K, (global_budget_iff _ _ _).mpr ⟨hS, pres, hw, hpos, v, hv, one.trans hpos⟩, ?_⟩
  exact Set.not_nonempty_iff_eq_empty.mp fun h =>
    (tailLinks_nonempty_iff_unbounded pres.univ hv).mp h ⟨1, one⟩

end InfiniteFamilies
