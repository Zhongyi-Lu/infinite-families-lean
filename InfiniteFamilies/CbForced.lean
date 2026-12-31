import InfiniteFamilies.TailDerivative
import InfiniteFamilies.TailForced

/-!
Ordinary Cantor-Bendixson derivatives and large maximal faces.
A finite window of forbidden insertions at the same derivative level
can be kept forbidden while lowering that level by one. At the first
limit take the maximum of the finitely many failure levels.
-/

namespace InfiniteFamilies

variable {K : Set (Set ℕ)} {A : Set ℕ} {a : Branch} {k : ℕ}

/-- Ordinary derivatives of a hereditary family decrease with the level. -/
theorem appendDerivative_iterate_antitone
    (down : ∀ s ∈ K, ∀ t : Set ℕ, t ⊆ s → t ∈ K) :
    Antitone (fun k : ℕ => appendDerivative^[k] K) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n with
  | zero =>
    intro s h
    obtain ⟨i, _, _, face⟩ := h 0
    exact down _ face s (Set.subset_insert i s)
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' appendDerivative n]
    rw [Function.iterate_succ_apply'] at ih
    intro s h m
    obtain ⟨i, hi, fresh, face⟩ := h m
    exact ⟨i, hi, fresh, ih face⟩

/-- A failure at level k+1 persists at level k after any sufficiently
late fresh extension. Finitely many such bounds can be respected together. -/
private theorem descend_avoiding (fin : ∀ s ∈ K, s.Finite) (D : Finset ℕ)
    (h : A ∈ appendDerivative^[k] K)
    (blocked : ∀ i ∈ D, i ∉ A → insert i A ∉ appendDerivative^[k] K) :
    ∃ B ∈ K, A ⊆ B ∧ B.ncard = A.ncard + k ∧
      ∀ i ∈ D, i ∉ A → insert i B ∉ K := by
  induction k generalizing A with
  | zero => exact ⟨A, h, Set.Subset.rfl, rfl, blocked⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at h blocked
    have threshold (i : ℕ) : ∃ n : ℕ, i ∈ D → i ∉ A →
        ¬ ∃ j ≥ n, j ∉ insert i A ∧ insert j (insert i A) ∈ appendDerivative^[k] K := by
      by_cases hi : i ∈ D ∧ i ∉ A
      · obtain ⟨n, hn⟩ := not_forall.mp (blocked i hi.1 hi.2)
        exact ⟨n, fun _ _ => hn⟩
      · exact ⟨0, fun hd ha => (hi ⟨hd, ha⟩).elim⟩
    choose m hm using threshold
    obtain ⟨j, hj, fresh, step⟩ := h (D.sup (fun i => max (m i) (i + 1)))
    have late (i : ℕ) (hi : i ∈ D) : m i ≤ j ∧ i < j :=
      max_le_iff.mp ((Finset.le_sup hi).trans hj)
    have block : ∀ i ∈ D, i ∉ insert j A →
        insert i (insert j A) ∉ appendDerivative^[k] K := by
      intro i hi hia face
      have old : i ∉ A := fun hmem => hia (Set.mem_insert_of_mem j hmem)
      rw [Set.insert_comm] at face
      exact hm i hi old ⟨j, (late i hi).1, by simp [fresh, (late i hi).2.ne'], face⟩
    obtain ⟨B, hb, sub, size, avoid⟩ := ih step block
    refine ⟨B, hb, (Set.subset_insert _ _).trans sub, ?_, fun i hi hia =>
      avoid i hi (by simp [hia, (late i hi).2.ne])⟩
    have finite := (fin _ hb).subset ((Set.subset_insert _ _).trans sub)
    rw [size, Set.ncard_insert_of_notMem fresh finite]
    omega

private theorem match_at_level (hp : TracePresentation Set.univ K) (D : Finset ℕ)
    (h : {i | a i = true} ∈ appendDerivative^[k] K)
    (blocked : ∀ i ∈ D, a i ≠ true → insert i {j | a j = true} ∉ appendDerivative^[k] K) :
    ∃ b ∈ largeMaximalPatterns K (({i | a i = true} : Set ℕ).ncard + k),
      {i | a i = true} ⊆ {i | b i = true} ∧ ∀ i ∈ D, b i = a i := by
  obtain ⟨_, fin, down, closed, _⟩ := (tracePresentation_iff _ _).mp hp
  obtain ⟨B, hb, sub, size, avoid⟩ := descend_avoiding fin D h blocked
  obtain ⟨b, maxb, ext⟩ := exists_maximal_pattern closed hb
  have inc := sub.trans ext
  refine ⟨b, ⟨maxb, size.ge.trans (Set.ncard_le_ncard ext (fin _ maxb.1))⟩,
    inc, fun i hi => Bool.eq_iff_iff.mpr ⟨?_, fun hia => inc hia⟩⟩
  intro hbi
  by_contra hia
  exact avoid i hi hia (down _ maxb.1 _ (Set.insert_subset hbi ext))

/-- At a finite derivative level k one can retain the maximal face and
add at least k labels while matching the given observation window. -/
theorem maximal_appendDerivative_large_extension (hp : TracePresentation Set.univ K)
    (ha : a ∈ maximalPatterns (appendDerivative^[k] K)) (D : Finset ℕ) :
    ∃ b ∈ largeMaximalPatterns K (({i | a i = true} : Set ℕ).ncard + k),
      {i | a i = true} ⊆ {i | b i = true} ∧ ∀ i ∈ D, b i = a i :=
  match_at_level hp D ha.1 (fun i _ hi face =>
    hi (ha.2 _ face (Set.subset_insert _ _) (Set.mem_insert i _)))

/-- A maximal face at the first limit can be extended to an arbitrarily
large maximal face of K matching any prescribed finite window. -/
theorem maximal_cbOmega_large_extension (hp : TracePresentation Set.univ K)
    (ha : a ∈ maximalPatterns (cbOmega K)) (N : ℕ) (D : Finset ℕ) :
    ∃ b ∈ largeMaximalPatterns K N, {i | a i = true} ⊆ {i | b i = true} ∧
      ∀ i ∈ D, b i = a i := by
  let S := {i | a i = true}
  have threshold (i : ℕ) : ∃ k, a i ≠ true → insert i S ∉ appendDerivative^[k] K := by
    by_cases hi : a i = true
    · exact ⟨0, fun h => (h hi).elim⟩
    have bad : insert i S ∉ cbOmega K := fun h =>
      hi (ha.2 _ h (Set.subset_insert i S) (Set.mem_insert i S))
    obtain ⟨k, hk⟩ := not_forall.mp (mt Set.mem_iInter.mpr bad)
    exact ⟨k, fun _ => hk⟩
  choose m hm using threshold
  let r := max N (D.sup m)
  have anti := appendDerivative_iterate_antitone ((tracePresentation_iff _ _).mp hp).2.2.1
  have block (i : ℕ) (hi : i ∈ D) (hne : a i ≠ true) :
      insert i S ∉ appendDerivative^[r] K :=
    fun h => hm i hne (anti ((Finset.le_sup hi).trans (le_max_right N _)) h)
  obtain ⟨b, ⟨hb, size⟩, sub, agree⟩ :=
    match_at_level hp D (a := a) (Set.mem_iInter.mp ha.1 r) block
  have low : N ≤ r := le_max_left _ _
  exact ⟨b, ⟨hb, low.trans ((Nat.le_add_left _ _).trans size)⟩, sub, agree⟩

/-- The two size bounds add when lifting a finite derivative. -/
theorem closure_large_appendDerivative_subset (hp : TracePresentation Set.univ K)
    (k N : ℕ) :
    closure (largeMaximalPatterns (appendDerivative^[k] K) N) ⊆
      closure (largeMaximalPatterns K (N + k)) := by
  refine closure_minimal ?_ isClosed_closure
  rintro a ⟨ha, size⟩
  apply closure_iff_finite_agreement.mpr
  intro D hD
  obtain ⟨b, ⟨hb, big⟩, _, agree⟩ := maximal_appendDerivative_large_extension hp ha hD.toFinset
  exact ⟨b, ⟨hb, (Nat.add_le_add_right size _).trans big⟩,
    fun i hi => agree i (hD.mem_toFinset.mpr hi)⟩

theorem closure_maximal_appendDerivative_subset_large (hp : TracePresentation Set.univ K)
    (k : ℕ) :
    closure (maximalPatterns (appendDerivative^[k] K)) ⊆ closure (largeMaximalPatterns K k) := by
  have h := closure_large_appendDerivative_subset hp k 0
  rw [Nat.zero_add] at h
  have sub : maximalPatterns (appendDerivative^[k] K) ⊆
      largeMaximalPatterns (appendDerivative^[k] K) 0 := fun _ ha => ⟨ha, Nat.zero_le _⟩
  exact (closure_mono sub).trans h

theorem forcedSizes_appendDerivative_subset (hp : TracePresentation Set.univ K) (k : ℕ) :
    forcedSizes (appendDerivative^[k] K) ⊆ forcedSizes K := by
  rintro _ ⟨a, ha, fin, size⟩
  have sub : largeMaximalPatterns K k ⊆ maximalPatterns K := fun _ h => h.1
  exact ⟨a, closure_mono sub (closure_maximal_appendDerivative_subset_large hp k ha), fin, size⟩

theorem maximal_cbOmega_limit (hp : TracePresentation Set.univ K)
    (ha : a ∈ maximalPatterns (cbOmega K)) (N : ℕ) :
    a ∈ closure (largeMaximalPatterns K N) := by
  apply closure_iff_finite_agreement.mpr
  intro D hD
  obtain ⟨b, hb, _, agree⟩ := maximal_cbOmega_large_extension hp ha N hD.toFinset
  exact ⟨b, hb, fun i hi => agree i (hD.mem_toFinset.mpr hi)⟩

theorem closure_maximal_cbOmega_subset_large (hp : TracePresentation Set.univ K) (N : ℕ) :
    closure (maximalPatterns (cbOmega K)) ⊆ closure (largeMaximalPatterns K N) :=
  closure_minimal (fun _ ha => maximal_cbOmega_limit hp ha N) isClosed_closure

theorem closure_maximal_cbOmega_subset (hp : TracePresentation Set.univ K) :
    closure (maximalPatterns (cbOmega K)) ⊆ closure (maximalPatterns K) :=
  (closure_maximal_cbOmega_subset_large hp 0).trans (closure_mono fun _ hb => hb.1)

theorem forcedSizes_cbOmega_subset (hp : TracePresentation Set.univ K) :
    forcedSizes (cbOmega K) ⊆ forcedSizes K := by
  rintro _ ⟨b, hb, fin, size⟩
  exact ⟨b, closure_maximal_cbOmega_subset hp hb, fin, size⟩

theorem closure_maximal_cbOmega_delta (hp : TracePresentation Set.univ K)
    (ha : a ∈ closure (maximalPatterns (cbOmega K))) :
    ∃ f : ℕ → Branch, (∀ n, f n ∈ maximalPatterns K) ∧
      StrictMono (fun n => ({i | f n i = true} : Set ℕ).ncard) ∧
      ∀ m n, m ≠ n → {i | f m i = true} ∩ {i | f n i = true} = {i | a i = true} :=
  (large_maximal_closure_iff_strict_delta hp a).mp
    (fun N => closure_maximal_cbOmega_subset_large hp N ha)

end InfiniteFamilies
