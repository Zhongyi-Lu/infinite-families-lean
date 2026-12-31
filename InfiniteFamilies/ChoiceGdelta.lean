import InfiniteFamilies.ChoiceTopology

/-!
The feasible pairs of a spectrum and a budget form a Gδ set in the
product of Cantor and Baire spaces. All tests use finitely many coordinates
under countable universal quantifiers and open existential conditions.
-/

namespace InfiniteFamilies

variable {X : Set Branch} {L J P : Set (Set ℕ)} {S : Set ℕ} {w v : ℕ → ℕ}

private abbrev ChoicePoint := Branch × (ℕ → ℕ)

private theorem open_spectrum_test (i : ℕ) (R : Bool → Prop) :
    IsOpen {q : ChoicePoint | R (q.1 i)} :=
  (isOpen_discrete {b | R b}).preimage ((continuous_apply i).comp continuous_fst)

private theorem open_budget_test (i : ℕ) (R : ℕ → Prop) :
    IsOpen {q : ChoicePoint | R (q.2 i)} :=
  (isOpen_discrete {n | R n}).preimage ((continuous_apply i).comp continuous_snd)

private theorem open_budget_comparison (i j : ℕ) :
    IsOpen {q : ChoicePoint | i ≤ j → q.2 i ≤ q.2 j} := by
  have cont : Continuous (fun q : ChoicePoint => (q.2 i, q.2 j)) :=
    ((continuous_apply i).comp continuous_snd).prodMk ((continuous_apply j).comp continuous_snd)
  exact (isOpen_discrete {p : ℕ × ℕ | i ≤ j → p.1 ≤ p.2}).preimage cont

/-- The support of the spectrum code is infinite exactly when there is
a true bit beyond every prescribed coordinate. -/
private theorem spectrum_infinite_iff (b : Branch) :
    ({i | b i = true} : Set ℕ).Infinite ↔ ∀ n : ℕ, ∃ i : ℕ, b i = true ∧ n < i :=
  ⟨fun h n => h.exists_gt n, fun h => Set.infinite_of_forall_exists_gt h⟩

/-- The feasible region is Gδ as soon as one compatible pair is known. -/
theorem LimitsCompatible.isGdelta_choices (h : LimitsCompatible S w X L J P)
    (hv : BudgetMatches (failureEdges (layerDown X)) v) : IsGδ (choiceSpace X L J P) := by
  have form : choiceSpace X L J P = {q : ChoicePoint |
      (∀ n : ℕ, ∃ i : ℕ, q.1 i = true ∧ n < i) ∧
      (∀ i : ℕ, i ∈ limitSizes X → q.1 i = true) ∧
      (∀ i j : ℕ, i ≤ j → q.2 i ≤ q.2 j) ∧
      (∀ i : ℕ, v i ≤ q.2 i) ∧
      (∀ _ : L.Nonempty, ∀ m : ℕ, ∃ i : ℕ, m < q.2 i) ∧
      (∀ _ : J.Nonempty, ∃ r : ℕ, 2 ≤ q.2 r)} := by
    ext q
    rw [choiceSpace, Set.mem_ofPred_eq, h.changeChoices hv, spectrum_infinite_iff]
    simp only [Set.mem_ofPred_eq, Set.subset_def, Pi.le_def, Monotone]
    push Not
    rfl
  rw [form]
  simp only [Set.ofPred_and]
  refine IsGδ.inter ?_ (IsGδ.inter ?_ (IsGδ.inter ?_ (IsGδ.inter ?_ (IsGδ.inter ?_ ?_))))
  · rw [Set.ofPred_forall]
    apply IsGδ.iInter
    intro n
    rw [Set.ofPred_exists]
    exact (isOpen_iUnion fun i => open_spectrum_test i (fun b => b = true ∧ n < i)).isGδ
  · rw [Set.ofPred_forall]
    exact IsGδ.iInter fun i => (open_spectrum_test i (fun b => i ∈ limitSizes X → b = true)).isGδ
  · rw [Set.ofPred_forall]
    apply IsGδ.iInter
    intro i
    rw [Set.ofPred_forall]
    exact IsGδ.iInter fun j => (open_budget_comparison i j).isGδ
  · rw [Set.ofPred_forall]
    exact IsGδ.iInter fun i => (open_budget_test i (fun n => v i ≤ n)).isGδ
  · rw [Set.ofPred_forall]
    apply IsGδ.iInter
    intro _
    rw [Set.ofPred_forall]
    apply IsGδ.iInter
    intro m
    rw [Set.ofPred_exists]
    exact (isOpen_iUnion fun i => open_budget_test i (fun n => m < n)).isGδ
  · rw [Set.ofPred_forall]
    apply IsGδ.iInter
    intro _
    rw [Set.ofPred_exists]
    exact (isOpen_iUnion fun i => open_budget_test i (fun n => 2 ≤ n)).isGδ

/-- No compatibility hypothesis is needed, since the empty region is open. -/
theorem isGdelta_choiceSpace (X : Set Branch) (L J P : Set (Set ℕ)) :
    IsGδ (choiceSpace X L J P) := by
  rcases (choiceSpace X L J P).eq_empty_or_nonempty with eq | ⟨q, h⟩
  · rw [eq]
    exact isOpen_empty.isGδ
  change LimitsCompatible {i | q.1 i = true} q.2 X L J P at h
  have hp := ((global_budget_iff _ _ _).mp h.2.2.2.1).2.1
  obtain ⟨v, hv, _⟩ := exists_unique_failure_budget hp.univ
  exact h.isGdelta_choices hv

end InfiniteFamilies
