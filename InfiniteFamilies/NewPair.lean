import InfiniteFamilies.ContinuousPad
import InfiniteFamilies.DerivativeUnion
import InfiniteFamilies.LimitPresentation
import InfiniteFamilies.TailSum

/-!
An isolated finite block of forbidden positive size forces new pairs.
All singletons are present, the deletion costs are unbounded and the
closed tail above the block already uses only permitted sizes.
-/

namespace InfiniteFamilies

private theorem padded_positive_tail {S : Set ℕ} (hS : S.Infinite) {j : ℕ} (pos : 0 < j) :
    ∃ L, TracePresentation S L ∧ (tailLinks L).Nonempty ∧
      (∀ s ∈ L, ∀ i ∈ s, j ≤ i) ∧ (∀ i, j ≤ i → ({i} : Set ℕ) ∈ L) := by
  let g (i : ℕ) := if j ≤ i then i else 0
  let A := capacityFamily g
  obtain ⟨empty,fin,_,closed⟩ := capacityFamily_properties g
  obtain ⟨U,cont,inc,add,rank⟩ := exists_continuous_pad_exact hS Set.infinite_univ j
  let X := code U '' supportSpace A
  have mem (s : Set ℕ) (hs : s ∈ A) : s.boolIndicator ∈ supportSpace A := by
    have eq : {i | s.boolIndicator i = true} = s :=
      Set.ext fun i => (s.mem_iff_boolIndicator i).symm
    change {i | s.boolIndicator i = true} ∈ A
    rwa [eq]
  have sub : A ⊆ layerDown X := by
    intro s hs
    exact ⟨_,⟨_,mem s hs,rfl⟩,fun i hi =>
      (code_true_iff U _ i).mpr (inc _ ((s.mem_iff_boolIndicator i).mp hi))⟩
  have pres : TracePresentation S (layerDown X) := by
    refine (largeLimits_layerDown_subset hS
      (show X.Nonempty from ⟨_,⟨_,mem _ empty,rfl⟩⟩)
      (closed.isCompact.image cont).isClosed ?_).1
    rintro _ ⟨b,hb,rfl⟩
    rw [show {i | code U b i = true} = U b from Set.ext (code_true_iff U b)]
    obtain ⟨f,e⟩ := rank b (fin _ hb)
    exact ⟨f,e.symm ▸ Nat.nth_mem_of_infinite (p := (· ∈ S)) hS _⟩
  have tail : ∅ ∈ tailLinks A := by
    refine (mem_tailLinks_capacityFamily_iff g _).mpr ⟨rfl,fun k => ?_⟩
    refine (Set.finite_Iio (max j k)).subset ?_
    intro i hi
    change g i < k at hi
    change i < max j k
    unfold g at hi
    split at hi <;> omega
  refine ⟨layerDown X,pres,⟨∅,monotone_tailLinks sub tail⟩,?_,?_⟩
  · rintro s ⟨_,⟨b,hb,rfl⟩,subb⟩ i hi
    by_contra out
    have old := (add b i ((code_true_iff U b i).mp (subb hi))).resolve_right
      (fun h => out h.2)
    have bad := hb {i} (by simpa using old) i (Finset.mem_singleton_self _)
    simp [g,out] at bad
  intro i hi
  apply sub
  rw [← Finset.coe_singleton,capacityFamily_finset]
  simpa [g,hi] using (show 1 ≤ i from pos.trans_le hi)

/-- If a positive size j is missing, every extension to the new spectrum
joins all j labels of the isolated block to a common outside label.
The extension need not preserve the cost or any limiting data. -/
theorem exists_new_pair_at_gap {S : Set ℕ} (hS : S.Infinite)
    {j : ℕ} (pos : 0 < j) (miss : j ∉ S) :
    ∃ K v, TracePresentation Set.univ K ∧ BudgetMatches (failureEdges K) v ∧
      (¬ ∃ M, ∀ i, v i ≤ M) ∧ (∀ i, ({i} : Set ℕ) ∈ K) ∧
      (∀ b ∈ closure (largeMaximalPatterns K (j+1)), ({i | b i = true} : Set ℕ).ncard ∈ S) ∧
      Set.Iio j ∈ K ∧ (∀ i < j, ∀ n ≥ j, ({i,n} : Set ℕ) ∉ K) ∧
      ∀ H, K ⊆ H → TracePresentation S H →
        ∃ n ≥ j, ∀ i < j, ({i,n} : Set ℕ) ∈ H ∧ ({i,n} : Set ℕ) ∉ K := by
  obtain ⟨L,pl,tail,late,one⟩ := padded_positive_tail hS pos
  let B := Set.powerset (Set.Iio j)
  let K := B ∪ L
  have pb : TracePresentation Set.univ B := by
    refine ⟨fun _ => Set.Iio j, ?_, fun _ => Set.finite_Iio _, fun _ => Set.mem_univ _, ?_⟩
    · intro i
      by_cases h : i ∈ Set.Iio j <;> simp [h,isClopen_empty,isClopen_univ]
    exact fun s => ⟨fun h => ⟨fun _ => false,h⟩,fun ⟨_,h⟩ => h⟩
  have pk : TracePresentation Set.univ K := pb.union pl.univ
  have card : (Set.Iio j).ncard = j := by
    rw [← Finset.coe_range,Set.ncard_coe_finset,Finset.card_range]
  have large : largeMaximalPatterns K (j+1) ⊆ maximalPatterns L := by
    rintro b ⟨hb,big⟩
    apply (maximalPatterns_union_subset B L hb).resolve_left
    intro h
    have le := Set.ncard_le_ncard (show {i | b i = true} ⊆ Set.Iio j from h.1) (Set.finite_Iio _)
    exact Nat.not_succ_le_self _ (big.trans (le.trans card.le))
  have block : Set.Iio j ∈ K := Or.inl Set.Subset.rfl
  have gap (i) (hi : i < j) (n) (hn : j ≤ n) : ({i,n} : Set ℕ) ∉ K := by
    rintro (h|h)
    · exact hn.not_gt (h (by simp : n ∈ ({i,n} : Set ℕ)))
    exact hi.not_ge (late _ h i (by simp))
  obtain ⟨v,hv,_⟩ := exists_unique_failure_budget pk
  refine ⟨K,v,pk,hv,(tailLinks_nonempty_iff_unbounded pk hv).mp
    (tail.mono (monotone_tailLinks (show L ⊆ K from Set.subset_union_right))),?_,
    fun b hb => ((tracePresentation_iff _ _).mp pl).2.2.2.2 _ (closure_mono large hb),
    block,gap,?_⟩
  · intro i
    rcases lt_or_ge i j with hi|hi
    · exact Or.inl (Set.singleton_subset_iff.mpr hi)
    exact Or.inr (one i hi)
  rintro H sub ⟨T,_,_,sizes,gen⟩
  obtain ⟨b,hb⟩ := (gen _).mp (sub block)
  have outside : ¬ T b ⊆ Set.Iio j := by
    intro le
    have h := sizes b
    rw [Set.Subset.antisymm le hb,card] at h
    exact miss h
  obtain ⟨n,mem,out⟩ := Set.not_subset.mp outside
  have hn : j ≤ n := le_of_not_gt out
  exact ⟨n,hn,fun i hi => ⟨(gen _).mpr ⟨b,
    Set.insert_subset (hb hi) (Set.singleton_subset_iff.mpr mem)⟩,gap i hi n hn⟩⟩

end InfiniteFamilies
