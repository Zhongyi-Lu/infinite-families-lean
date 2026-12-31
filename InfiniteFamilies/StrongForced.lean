import InfiniteFamilies.TailDerivative
import InfiniteFamilies.TailForced

/-!
A failure at the kth strong derivative can be made into a failure in the
original family by adding k fresh labels. Each new label may be chosen
arbitrarily late, so a competing strong rank loses at most k steps. This
gives finite-union stability at ω and a way to exclude finitely many
unwanted vertices when looking for large maximal extensions.
-/

namespace InfiniteFamilies

variable {K L : Set (Set ℕ)} {A P : Set ℕ} {a : Branch} {r k : ℕ}

/-- Eliminate one obstruction while reserving r strong steps. The finite
set P represents extra labels that are tested only in the second family. -/
theorem strongDerivative_avoid (hf : P.Finite)
    (h : A ∈ strongDerivative^[r+k] K) (bad : P ∪ A ∉ strongDerivative^[k] L) :
    ∃ B, A ⊆ B ∧ B ∈ strongDerivative^[r] K ∧ P ∪ B ∉ L := by
  induction k generalizing A with
  | zero => exact ⟨A, Set.Subset.rfl, h, bad⟩
  | succ k ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply'] at h
    rw [Function.iterate_succ_apply'] at bad
    obtain ⟨m, hm⟩ := hf.exists_le
    obtain ⟨n, hn⟩ := h
    have fail : ∃ i ≥ max n (m+1), insert i (P ∪ A) ∉ strongDerivative^[k] L := by
      by_contra! no
      apply bad
      refine ⟨max n (m+1), fun i hi => ⟨?_, no i hi⟩⟩
      rintro (hp | ha)
      · exact (hm i hp).not_gt ((le_max_right _ _).trans hi)
      · exact (hn i ((le_max_left _ _).trans hi)).1 ha
    obtain ⟨i, hi, miss⟩ := fail
    rw [← Set.union_insert] at miss
    obtain ⟨B, sub, hit, fail⟩ := ih (hn i ((le_max_left _ _).trans hi)).2 miss
    exact ⟨B, (Set.subset_insert _ _).trans sub, hit, fail⟩

theorem strong_iterate_down (down : ∀ s ∈ K, ∀ t : Set ℕ, t ⊆ s → t ∈ K)
    (n : ℕ) : ∀ s ∈ strongDerivative^[n] K, ∀ t : Set ℕ, t ⊆ s → t ∈ strongDerivative^[n] K := by
  induction n with
  | zero => exact down
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rintro s ⟨m, hm⟩ t sub
    exact ⟨m, fun i hi => ⟨fun h => (hm i hi).1 (sub h),
      ih _ (hm i hi).2 _ (Set.insert_subset_insert sub)⟩⟩

private theorem strong_iterate_mono (sub : K ⊆ L) (n : ℕ) :
    strongDerivative^[n] K ⊆ strongDerivative^[n] L := by
  induction n with
  | zero => exact sub
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rintro s ⟨m, hm⟩
    exact ⟨m, fun i hi => ⟨(hm i hi).1, ih (hm i hi).2⟩⟩

private theorem strong_union_remove (down : ∀ s ∈ L, ∀ t : Set ℕ, t ⊆ s → t ∈ L)
    (h : A ∈ strongDerivative^[r] (K ∪ L)) (bad : A ∉ L) : A ∈ strongDerivative^[r] K := by
  induction r generalizing A with
  | zero => exact Or.resolve_right h bad
  | succ r ih =>
    rw [Function.iterate_succ_apply'] at h ⊢
    obtain ⟨m, hm⟩ := h
    exact ⟨m, fun i hi => ⟨(hm i hi).1, ih (hm i hi).2
      (fun h => bad (down _ h _ (Set.subset_insert _ _)))⟩⟩

/-- The first limit of strong derivatives distributes over binary unions
of hereditary families, even though the first derivative need not. -/
theorem strongOmega_union (dk : ∀ s ∈ K, ∀ t : Set ℕ, t ⊆ s → t ∈ K)
    (dl : ∀ s ∈ L, ∀ t : Set ℕ, t ⊆ s → t ∈ L) :
    strongOmega (K ∪ L) = strongOmega K ∪ strongOmega L := by
  ext A
  constructor
  · intro h
    by_cases hL : A ∈ strongOmega L
    · exact Or.inr hL
    obtain ⟨k, hk⟩ := not_forall.mp (mt Set.mem_iInter.mpr hL)
    refine Or.inl (Set.mem_iInter.mpr fun r => ?_)
    obtain ⟨B, sub, hr, bad⟩ := strongDerivative_avoid (L := L) Set.finite_empty
      (Set.mem_iInter.mp h (r+k)) (by simpa using hk)
    rw [Set.empty_union] at bad
    exact strong_iterate_down dk r B (strong_union_remove dl hr bad) A sub
  · rintro (h | h)
    · exact Set.mem_iInter.mpr fun n => strong_iterate_mono Set.subset_union_left n
        (Set.mem_iInter.mp h n)
    · exact Set.mem_iInter.mpr fun n => strong_iterate_mono Set.subset_union_right n
        (Set.mem_iInter.mp h n)

/-- Eliminate one vertex at a time. The sum of the obstruction orders
suffices, with any preassigned number of strong steps left over. -/
private theorem strong_avoid_window (down : ∀ s ∈ K, ∀ t : Set ℕ, t ⊆ s → t ∈ K)
    (D : Finset ℕ) (w : ℕ → ℕ) (bad : ∀ i ∈ D, insert i A ∉ strongDerivative^[w i] K)
    (h : A ∈ strongDerivative^[r + ∑ i ∈ D, w i] K) :
    ∃ B, A ⊆ B ∧ B ∈ strongDerivative^[r] K ∧ ∀ i ∈ D, insert i B ∉ K := by
  induction D using Finset.induction_on generalizing r with
  | empty => exact ⟨A, Set.Subset.rfl, by simpa using h, by simp⟩
  | @insert i D hD ih =>
    rw [Finset.sum_insert hD, ← Nat.add_assoc] at h
    obtain ⟨B, sub, hr, avoid⟩ := ih (fun j hj => bad j (Finset.mem_insert_of_mem hj)) h
    have miss : {i} ∪ B ∉ strongDerivative^[w i] K := by
      rw [Set.singleton_union]
      exact fun h => bad i (Finset.mem_insert_self _ _)
        (strong_iterate_down down _ _ h _ (Set.insert_subset_insert sub))
    obtain ⟨C, sub', hc, absent⟩ := strongDerivative_avoid (Set.finite_singleton i) hr miss
    rw [Set.singleton_union] at absent
    refine ⟨C, sub.trans sub', hc, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact absent
    · exact fun h => avoid j hj (down _ h _ (Set.insert_subset_insert sub'))

private theorem strong_large_face (fin : ∀ s ∈ K, s.Finite)
    (h : A ∈ strongDerivative^[r] K) :
    ∃ B ∈ K, A ⊆ B ∧ A.ncard + r ≤ B.ncard := by
  induction r generalizing A with
  | zero => exact ⟨A, h, Set.Subset.rfl, le_rfl⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply'] at h
    obtain ⟨m, hm⟩ := h
    obtain ⟨fresh, face⟩ := hm m le_rfl
    obtain ⟨B, hb, sub, size⟩ := ih face
    have inc := (Set.subset_insert m A).trans sub
    rw [Set.ncard_insert_of_notMem fresh ((fin _ hb).subset inc)] at size
    exact ⟨B, hb, inc, by omega⟩

/-- Every finite window can be respected while extending a maximal face
of the strong ω-derivative to an arbitrarily large maximal face of K. -/
theorem maximal_strongOmega_large_extension (hp : TracePresentation Set.univ K)
    (ha : a ∈ maximalPatterns (strongOmega K)) (N : ℕ) (D : Finset ℕ) :
    ∃ b ∈ largeMaximalPatterns K N, {i | a i = true} ⊆ {i | b i = true} ∧
      ∀ i ∈ D, b i = a i := by
  obtain ⟨_, fin, down, closed, _⟩ := (tracePresentation_iff _ _).mp hp
  let A := {i | a i = true}
  let E := D.filter fun i => a i ≠ true
  have missing (i : ℕ) : ∃ k : ℕ, i ∈ E → insert i A ∉ strongDerivative^[k] K := by
    by_cases hi : i ∈ E
    · have bad : insert i A ∉ strongOmega K := fun h =>
        (Finset.mem_filter.mp hi).2 (ha.2 _ h (Set.subset_insert _ _) (Set.mem_insert _ _))
      obtain ⟨k, hk⟩ := not_forall.mp (mt Set.mem_iInter.mpr bad)
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose w hw using missing
  obtain ⟨B, sub, rank, avoid⟩ := strong_avoid_window down E w hw
    (Set.mem_iInter.mp ha.1 (N + ∑ i ∈ E, w i))
  obtain ⟨C, hc, extend, size⟩ := strong_large_face fin rank
  obtain ⟨b, hb, inc⟩ := exists_maximal_pattern closed hc
  have full := extend.trans inc
  have fix := sub.trans full
  refine ⟨b, ⟨hb, ?_⟩, fix, fun i hi => Bool.eq_iff_iff.mpr ⟨?_, fun h => fix h⟩⟩
  · exact (Nat.le_add_left _ _).trans (size.trans (Set.ncard_le_ncard inc (fin _ hb.1)))
  · intro hit
    by_contra ne
    exact avoid i (Finset.mem_filter.mpr ⟨hi, ne⟩) (down _ hb.1 _ (Set.insert_subset hit full))

theorem maximal_strongOmega_limit (hp : TracePresentation Set.univ K)
    (ha : a ∈ maximalPatterns (strongOmega K)) (N : ℕ) :
    a ∈ closure (largeMaximalPatterns K N) := by
  apply closure_iff_finite_agreement.mpr
  intro D hD
  obtain ⟨b, hb, _, agree⟩ := maximal_strongOmega_large_extension hp ha N hD.toFinset
  exact ⟨b, hb, fun i hi => agree i (hD.mem_toFinset.mpr hi)⟩

theorem closure_maximal_strongOmega_subset_large (hp : TracePresentation Set.univ K) (N : ℕ) :
    closure (maximalPatterns (strongOmega K)) ⊆ closure (largeMaximalPatterns K N) :=
  closure_minimal (fun _ ha => maximal_strongOmega_limit hp ha N) isClosed_closure

theorem closure_maximal_strongOmega_subset (hp : TracePresentation Set.univ K) :
    closure (maximalPatterns (strongOmega K)) ⊆ closure (maximalPatterns K) :=
  (closure_maximal_strongOmega_subset_large hp 0).trans (closure_mono fun _ hb => hb.1)

theorem forcedSizes_strongOmega_subset (hp : TracePresentation Set.univ K) :
    forcedSizes (strongOmega K) ⊆ forcedSizes K := by
  rintro _ ⟨b, hb, fin, size⟩
  exact ⟨b, closure_maximal_strongOmega_subset hp hb, fin, size⟩

theorem closure_maximal_strongOmega_delta (hp : TracePresentation Set.univ K)
    (ha : a ∈ closure (maximalPatterns (strongOmega K))) :
    ∃ f : ℕ → Branch, (∀ n, f n ∈ maximalPatterns K) ∧
      StrictMono (fun n => ({i | f n i = true} : Set ℕ).ncard) ∧
      ∀ m n, m ≠ n → {i | f m i = true} ∩ {i | f n i = true} = {i | a i = true} :=
  (large_maximal_closure_iff_strict_delta hp a).mp fun N =>
    closure_maximal_strongOmega_subset_large hp N ha

end InfiniteFamilies
