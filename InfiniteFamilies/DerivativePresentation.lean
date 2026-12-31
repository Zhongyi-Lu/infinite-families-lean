import InfiniteFamilies.CbForced
import InfiniteFamilies.StrongForced
import InfiniteFamilies.TailBudgetBasic

/-!
Nonempty derivatives retain the original presentation spectrum and do
not increase the deletion budget. Nonemptiness of the strong derivative
at the first limit also forces the original budget to reach two.
-/

namespace InfiniteFamilies

variable {S : Set ℕ} {K L : Set (Set ℕ)} {v u w : ℕ → ℕ}

/-- A hereditary subfamily of a compact family of finite faces is closed:
a finite observation can test the entire support of a limit point. It
suffices to check that it introduces no new forced sizes. -/
theorem TracePresentation.restrict_of_forcedSizes (hp : TracePresentation S K)
    (sub : L ⊆ K) (hne : L.Nonempty) (down : ∀ s ∈ L, ∀ t : Set ℕ, t ⊆ s → t ∈ L)
    (forced : forcedSizes L ⊆ forcedSizes K) : TracePresentation S L := by
  obtain ⟨_, fin, _, closed, allowed⟩ := (tracePresentation_iff_forcedSizes _ _).mp hp
  obtain ⟨s, hs⟩ := hne
  apply (tracePresentation_iff_forcedSizes _ _).mpr
  refine ⟨down s hs _ (Set.empty_subset _), fun t ht => fin _ (sub ht), down,
    isClosed_of_closure_subset ?_, forced.trans allowed⟩
  intro b hb
  have inc : supportSpace L ⊆ supportSpace K := fun _ h => sub h
  have face := closure_minimal inc closed hb
  obtain ⟨a, ha, agree⟩ := closure_iff_finite_agreement.mp hb _ (fin _ face)
  exact down _ ha _ (fun i hi => (agree i hi).trans hi)

theorem appendDerivative_iterate_down (down : ∀ s ∈ K, ∀ t : Set ℕ, t ⊆ s → t ∈ K)
    (n : ℕ) :
    ∀ s ∈ appendDerivative^[n] K, ∀ t : Set ℕ, t ⊆ s → t ∈ appendDerivative^[n] K := by
  induction n with
  | zero => exact down
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro s hs t sub m
    obtain ⟨i, hi, fresh, face⟩ := hs m
    exact ⟨i, hi, fun h => fresh (sub h), ih _ face _ (Set.insert_subset_insert sub)⟩

theorem appendDerivative_presentation (hp : TracePresentation S K) (n : ℕ)
    (hne : (appendDerivative^[n] K).Nonempty) :
    TracePresentation S (appendDerivative^[n] K) := by
  have down := ((tracePresentation_iff _ _).mp hp).2.2.1
  exact hp.restrict_of_forcedSizes (appendDerivative_iterate_antitone down (Nat.zero_le n))
    hne (appendDerivative_iterate_down down n) (forcedSizes_appendDerivative_subset hp.univ n)

theorem cbOmega_subset (K : Set (Set ℕ)) : cbOmega K ⊆ K :=
  fun _ h => Set.mem_iInter.mp h 0

theorem strongOmega_subset (K : Set (Set ℕ)) : strongOmega K ⊆ K :=
  fun _ h => Set.mem_iInter.mp h 0

theorem cbOmega_presentation (hp : TracePresentation S K) (hne : (cbOmega K).Nonempty) :
    TracePresentation S (cbOmega K) := by
  have down := ((tracePresentation_iff _ _).mp hp).2.2.1
  refine hp.restrict_of_forcedSizes (cbOmega_subset K) hne ?_ (forcedSizes_cbOmega_subset hp.univ)
  exact fun s hs t sub => Set.mem_iInter.mpr fun n =>
    appendDerivative_iterate_down down n s (Set.mem_iInter.mp hs n) t sub

theorem strongOmega_presentation (hp : TracePresentation S K)
    (hne : (strongOmega K).Nonempty) : TracePresentation S (strongOmega K) := by
  have down := ((tracePresentation_iff _ _).mp hp).2.2.1
  refine hp.restrict_of_forcedSizes (strongOmega_subset K) hne ?_
    (forcedSizes_strongOmega_subset hp.univ)
  exact fun s hs t sub => Set.mem_iInter.mpr fun n =>
    strong_iterate_down down n s (Set.mem_iInter.mp hs n) t sub

theorem tailLinks_presentation (hp : TracePresentation S K) (hne : (tailLinks K).Nonempty) :
    TracePresentation S (tailLinks K) :=
  hp.restrict_of_forcedSizes (tailLinks_subset K) hne (tailLinks_properties hp.univ).2.1
    (forcedSizes_tailLinks_subset hp.univ)

theorem cbOmega_budget_le (hp : TracePresentation Set.univ K)
    (hv : BudgetMatches (failureEdges K) v) (hne : (cbOmega K).Nonempty)
    (hu : BudgetMatches (failureEdges (cbOmega K)) u) : u ≤ v :=
  failure_budget_mono (cbOmega_presentation hp hne) hp hu hv (cbOmega_subset K)

theorem strongOmega_budget_le (hp : TracePresentation Set.univ K)
    (hv : BudgetMatches (failureEdges K) v) (hne : (strongOmega K).Nonempty)
    (hu : BudgetMatches (failureEdges (strongOmega K)) u) : u ≤ v :=
  failure_budget_mono (strongOmega_presentation hp hne) hp hu hv (strongOmega_subset K)

theorem tailLinks_budget_le (hp : TracePresentation Set.univ K)
    (hv : BudgetMatches (failureEdges K) v) (hne : (tailLinks K).Nonempty)
    (hu : BudgetMatches (failureEdges (tailLinks K)) u) : u ≤ v :=
  failure_budget_mono (tailLinks_presentation hp hne) hp hu hv (tailLinks_subset K)

/-- The first strong step forces all sufficiently late singletons to be
faces. Deleting the preceding finite segment rules out width one. -/
theorem strongOmega_eventually_two (hp : TracePresentation Set.univ K)
    (hv : BudgetMatches (failureEdges K) v) (hne : (strongOmega K).Nonempty) :
    ∃ r, 2 ≤ v r := by
  obtain ⟨A, hA⟩ := hne
  obtain ⟨m, hm⟩ := (show A ∈ strongDerivative K from Set.mem_iInter.mp hA 1)
  obtain ⟨he, _, down, _, _⟩ := (tracePresentation_iff _ _).mp hp
  refine ⟨m, ?_⟩
  by_contra! low
  obtain ⟨t, size, dis, bad⟩ := not_hits_minimalEdges_iff.mp
    ((hv m 1).mpr (by omega) (Finset.range m) (by simp))
  have nz : t.card ≠ 0 := fun h => bad (by simpa [Finset.card_eq_zero.mp h] using he)
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (show t.card = 1 by omega)
  have late : m ≤ i := le_of_not_gt fun h =>
    Finset.disjoint_left.mp dis (Finset.mem_singleton_self i) (Finset.mem_range.mpr h)
  exact bad (down _ (hm i late).2 _ (by simp))

/-- A finite stock permits no arbitrarily late one-point extension. -/
theorem cbOmega_powerset {A : Set ℕ} (fin : A.Finite) : cbOmega (Set.powerset A) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro s hs
  obtain ⟨m, hm⟩ := fin.exists_le
  have step : s ∈ appendDerivative (Set.powerset A) := Set.mem_iInter.mp hs 1
  obtain ⟨i, hi, _, face⟩ := step (m + 1)
  exact (hm i (face (Set.mem_insert i s))).not_gt hi

/-- A single allowed finite support can be the entire stock of labels
in the local failure family, with any admissible global budget. -/
theorem global_budget_powerset (hS : S.Infinite) (hw : Monotone w)
    (hpos : ∀ i, 0 < w i) {A : Set ℕ} (fin : A.Finite) (allowed : A.ncard ∈ S) :
    GlobalBudget S (Set.powerset A) w := by
  have pres : TracePresentation S (Set.powerset A) := by
    refine ⟨fun _ => A, ?_, fun _ => fin, fun _ => allowed, ?_⟩
    · intro i
      by_cases h : i ∈ A <;> simp [h, isClopen_empty, isClopen_univ]
    · exact fun s => ⟨fun h => ⟨fun _ => false, h⟩, fun ⟨_, h⟩ => h⟩
  obtain ⟨v, hv, _⟩ := exists_unique_failure_budget pres.univ
  have one : v ≤ (fun _ => 1) := by
    apply (budgetMatches_le_iff_avoid pres.univ hv _).mpr
    intro r D _
    obtain ⟨i, _, fresh⟩ := Set.infinite_univ.exists_notMem_finset (fin.toFinset ∪ D)
    refine ⟨{i}, le_of_eq (Finset.card_singleton _), ?_, Finset.disjoint_singleton_left.mpr
      (fun h => fresh (Finset.mem_union_right _ h))⟩
    exact fun h => fresh (Finset.mem_union_left _
      (fin.mem_toFinset.mpr (h (Finset.mem_singleton_self _))))
  exact (global_budget_iff _ _ _).mpr ⟨hS, pres, hw, hpos, v, hv, one.trans hpos⟩

/-- Empty derivatives are compatible with every permitted global profile. -/
theorem global_budget_empty_derivatives (hS : S.Infinite) (hw : Monotone w)
    (hpos : ∀ i, 0 < w i) : ∃ K, GlobalBudget S K w ∧ tailLinks K = ∅ ∧
      strongOmega K = ∅ ∧ cbOmega K = ∅ := by
  obtain ⟨n, hn⟩ := hS.nonempty
  let A := (Finset.range n : Set ℕ)
  have fin : A.Finite := (Finset.range n).finite_toSet
  have size : A.ncard ∈ S := by simpa only [A, Set.ncard_coe_finset, Finset.card_range] using hn
  have hg := global_budget_powerset hS hw hpos fin size
  have hp := ((global_budget_iff _ _ _).mp hg).2.1.univ
  have empty := cbOmega_powerset fin
  exact ⟨Set.powerset A, hg, Set.eq_empty_of_subset_empty
    ((tailLinks_subset_cbOmega hp).trans empty.subset),
    Set.eq_empty_of_subset_empty ((strongOmega_subset_cbOmega _).trans empty.subset), empty⟩

end InfiniteFamilies
