import InfiniteFamilies.TailInverse
import InfiniteFamilies.TailWitness
import InfiniteFamilies.TailForced

/-!
On an unbounded budget curve only finitely many budgets have any
particular cost. A single finite window at that cost can protect all
of their transversal witnesses in the simultaneous inverse.
-/

namespace InfiniteFamilies

variable {S : Set ℕ} {L K : Set (Set ℕ)} {v w : ℕ → ℕ}

/-- Preserve an unbounded upper budget bound by protecting one finite
window per size. The window need not be effective. -/
theorem exists_budget_window (hp : TracePresentation Set.univ L)
    (hv : BudgetMatches (failureEdges L) v) (hle : v ≤ w) (hw : Monotone w)
    (hu : ¬ ∃ M, ∀ i, w i ≤ M) :
    ∃ g : ℕ → ℕ, ∀ K, TracePresentation Set.univ K → WindowAgreement L K g →
      ∀ u, BudgetMatches (failureEdges K) u → u ≤ w := by
  choose d hd using exists_window_witness hp hv hle
  push Not at hu
  choose j hj using hu
  let g := fun m => (Finset.range (j m)).sup d
  refine ⟨g, fun K hk agree u hb => ?_⟩
  apply (budgetMatches_le_iff_avoid hk hb w).mpr
  intro r D hD
  obtain ⟨t, ht, small, bad, dis⟩ := hd r D hD
  have lt : r < j (w r) := lt_of_not_ge fun h => (hj (w r)).not_ge (hw h)
  have le : d r ≤ g t.card := by
    rw [ht]
    exact Finset.le_sup (f := d) (Finset.mem_range.mpr lt)
  exact ⟨t, ht.le, fun h => bad ((agree t fun i hi => (small i hi).trans_le le).mp h), dis⟩

/-- All three derivatives admit the same preimage with prescribed
spectrum and unbounded global budget. -/
theorem global_budget_inverse (h : GlobalBudget S L w)
    (hu : ¬ ∃ M, ∀ i, w i ≤ M) :
    ∃ K, GlobalBudget S K w ∧ tailLinks K = L ∧ strongOmega K = L ∧ cbOmega K = L := by
  obtain ⟨hS, hp, hw, pos, v, hv, hle⟩ := (global_budget_iff S L w).mp h
  obtain ⟨g, protect⟩ := exists_budget_window hp.univ hv hle hw hu
  obtain ⟨K, hk, ht, hs, hc, agree⟩ := exists_protected_inverse hS hp g
  obtain ⟨u, hb, _⟩ := exists_unique_failure_budget hk.univ
  exact ⟨K, (global_budget_iff S K w).mpr
    ⟨hS, hk, hw, pos, u, hb, protect K hk.univ agree u hb⟩, ht, hs, hc⟩

/-- When the target's own local curve is unbounded, the new center may
have exactly that curve. No amplification of the global width is needed. -/
theorem same_local_budget_inverse (hS : S.Infinite) (hp : TracePresentation S L)
    (hv : BudgetMatches (failureEdges L) v) (hu : ¬ ∃ M, ∀ i, v i ≤ M) :
    ∃ K, TracePresentation S K ∧ BudgetMatches (failureEdges K) v ∧
      tailLinks K = L ∧ strongOmega K = L ∧ cbOmega K = L := by
  obtain ⟨hw, pos⟩ := hv.monotone_pos hp.univ
  have hg := (global_budget_iff S L v).mpr ⟨hS, hp, hw, pos, v, hv, le_rfl⟩
  obtain ⟨K, h, ht, hs, hc⟩ := global_budget_inverse hg hu
  obtain ⟨_, hk, _, _, u, hb, le⟩ := (global_budget_iff S K v).mp h
  have sub : L ⊆ K := ht ▸ tailLinks_subset K
  have eq := le_antisymm le (failure_budget_mono hp.univ hk.univ hv hb sub)
  exact ⟨K, hk, eq ▸ hb, ht, hs, hc⟩

/-- Necessary data at a nonempty uniform tail. -/
theorem GlobalBudget.of_tailLinks (h : GlobalBudget S K w)
    (hne : (tailLinks K).Nonempty) :
    GlobalBudget S (tailLinks K) w ∧ ¬ ∃ M, ∀ i, w i ≤ M := by
  obtain ⟨hS, hk, hw, pos, u, hb, le⟩ := (global_budget_iff S K w).mp h
  obtain ⟨fin, down, closed⟩ := tailLinks_properties hk.univ
  obtain ⟨A, ha⟩ := hne
  have hs := ((tracePresentation_iff_forcedSizes _ _).mp hk).2.2.2.2
  have hp : TracePresentation S (tailLinks K) := (tracePresentation_iff_forcedSizes _ _).mpr
    ⟨down _ ha _ (Set.empty_subset _), fin, down, closed,
      (forcedSizes_tailLinks_subset hk.univ).trans hs⟩
  obtain ⟨v, hv, _⟩ := exists_unique_failure_budget hp.univ
  have lower := failure_budget_mono hp.univ hk.univ hv hb (tailLinks_subset K)
  refine ⟨(global_budget_iff _ _ _).mpr ⟨hS, hp, hw, pos, v, hv, lower.trans le⟩, ?_⟩
  rintro ⟨m, hm⟩
  exact (tailLinks_nonempty_iff_unbounded hk.univ hb).mp ⟨A, ha⟩
    ⟨m, fun i => (le i).trans (hm i)⟩

/-- Complete range including the empty family. Only a nonempty uniform
tail forces an unbounded global budget. -/
theorem tailLinks_global_budget_iff (S : Set ℕ) (L : Set (Set ℕ)) (w : ℕ → ℕ) :
    (∃ K, GlobalBudget S K w ∧ tailLinks K = L) ↔
      (L = ∅ ∧ S.Infinite ∧ Monotone w ∧ ∀ i, 0 < w i) ∨
      (GlobalBudget S L w ∧ ¬ ∃ M, ∀ i, w i ≤ M) := by
  constructor
  · rintro ⟨K, h, rfl⟩
    rcases (tailLinks K).eq_empty_or_nonempty with he | hn
    · obtain ⟨hS, _, hw, pos, _⟩ := (global_budget_iff _ _ _).mp h
      exact Or.inl ⟨he, hS, hw, pos⟩
    exact Or.inr (h.of_tailLinks hn)
  · rintro (⟨rfl, hS, hw, pos⟩ | ⟨h, hu⟩)
    · exact global_budget_empty_tail hS hw pos
    obtain ⟨K, hk, ht, _⟩ := global_budget_inverse h hu
    exact ⟨K, hk, ht⟩

end InfiniteFamilies
