import InfiniteFamilies.UnforcedFace

/-!
Tail extensions of a fixed face. At each finite size one common tail of
the enumeration must work for all tests, including those of smaller size.
An equivalent finite-transversal condition shows invariance under relabeling.
-/

namespace InfiniteFamilies

/-- For each k, every test of size at most k supported on a sufficiently
late tail can be adjoined to A while staying in K. -/
def tailLinks (K : Set (Set ℕ)) : Set (Set ℕ) :=
  {A | ∀ k : ℕ, ∃ n : ℕ, ∀ t : Finset ℕ, t.card ≤ k →
    (∀ i ∈ t, n ≤ i) → A ∪ (t : Set ℕ) ∈ K}

variable {K : Set (Set ℕ)} {A : Set ℕ}

private theorem face_of_disjoint_hits (hp : TracePresentation Set.univ K)
    (h : ∀ k, ∃ D, Hits (failureEdges K k) D ∧ Disjoint A (D : Set ℕ)) :
    A ∈ K := by
  have hc := ((tracePresentation_iff _ _).mp hp).2.2.2.1
  have lim : A.boolIndicator ∈ closure {b : Branch | {i | b i = true} ∈ K} := by
    apply closure_iff_finite_agreement.mpr
    intro W hW
    obtain ⟨s, hs⟩ := (hW.inter_of_right A).exists_finset_coe
    obtain ⟨D, hd, ha⟩ := h s.card
    have face : (s : Set ℕ) ∈ K := by
      by_contra bad
      apply (not_hits_minimalEdges_iff.mpr ⟨s, le_rfl, Finset.disjoint_left.mpr ?_, bad⟩) hd
      intro i hi
      exact Set.disjoint_left.mp ha (((Set.ext_iff.mp hs i).mp hi).1)
    refine ⟨(s : Set ℕ).boolIndicator, ?_, fun i hi => Bool.eq_iff_iff.mpr ?_⟩
    · change (s : Set ℕ).boolIndicator ⁻¹' {true} ∈ K
      rwa [Set.preimage_boolIndicator_true]
    · rw [← Set.mem_iff_boolIndicator, ← Set.mem_iff_boolIndicator, hs, Set.mem_inter_iff,
        and_iff_left hi]
  rw [hc.closure_eq] at lim
  change A.boolIndicator ⁻¹' {true} ∈ K at lim
  rwa [Set.preimage_boolIndicator_true] at lim

/-- A admits every bounded-size tail extension iff it can be avoided by
a finite transversal at every level. No intersection stability is needed. -/
theorem mem_tailLinks_iff_disjoint_hits (hp : TracePresentation Set.univ K) (A : Set ℕ) :
    A ∈ tailLinks K ↔ ∀ k, ∃ D, Hits (failureEdges K k) D ∧ Disjoint A (D : Set ℕ) := by
  classical
  obtain ⟨_, fin, down, _, _⟩ := (tracePresentation_iff _ _).mp hp
  constructor
  · intro h k
    obtain ⟨n, hn⟩ := h k
    let D := (Finset.range n).filter fun i => i ∉ A
    refine ⟨D, ?_, Set.disjoint_left.mpr fun _ hi hd => (Finset.mem_filter.mp hd).2 hi⟩
    by_contra bad
    obtain ⟨t, ht, hd, htK⟩ := not_hits_minimalEdges_iff.mp bad
    let u := t.filter fun i => n ≤ i
    have hu := hn u ((Finset.card_filter_le _ _).trans ht)
      (fun _ hi => (Finset.mem_filter.mp hi).2)
    apply htK
    apply down _ hu
    intro i hi
    by_cases ha : i ∈ A
    · exact Or.inl ha
    · exact Or.inr (Finset.mem_filter.mpr ⟨hi, le_of_not_gt fun hlt =>
        Finset.disjoint_left.mp hd hi
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ha⟩)⟩)
  · intro h k
    obtain ⟨s, hs⟩ := (fin _ (face_of_disjoint_hits hp h)).exists_finset_coe
    obtain ⟨D, hd, ha⟩ := h (s.card + k)
    obtain ⟨m, hm⟩ := D.finite_toSet.exists_le
    refine ⟨m+1, fun t ht late => ?_⟩
    rw [← hs, ← Finset.coe_union]
    by_contra bad
    have le := (Finset.card_union_le s t).trans (Nat.add_le_add_left ht _)
    apply (not_hits_minimalEdges_iff.mpr ⟨s ∪ t, le, Finset.disjoint_left.mpr ?_, bad⟩) hd
    intro i hi hiD
    rcases Finset.mem_union.mp hi with his | hit
    · exact Set.disjoint_left.mp ha ((Set.ext_iff.mp hs i).mp his) hiD
    · exact (hm i hiD).not_gt (late i hit)

/-- Under intersection stability and finite transversals at all levels,
the never-forced face is the greatest set admitting uniform tail extensions. -/
theorem mem_tailLinks_iff_subset_unforced (hp : TracePresentation Set.univ K)
    (hm : HitMeetClosed (failureEdges K)) (ht : ∀ k, ∃ D, Hits (failureEdges K k) D)
    (A : Set ℕ) :
    A ∈ tailLinks K ↔ A ⊆ unforcedVertices (failureEdges K) := by
  rw [mem_tailLinks_iff_disjoint_hits hp]
  constructor
  · intro h i hi k hf
    obtain ⟨D, hd, ha⟩ := h k
    exact Set.disjoint_left.mp ha hi (hf D hd)
  · intro sub k
    obtain ⟨D, hd⟩ := ht k
    let G := forcedVertices (failureEdges K k)
    have fin : G.Finite := D.finite_toSet.subset ((hits_iff_forced_of_meet (hm k) D).mp hd)
    refine ⟨fin.toFinset, (hits_iff_forced_of_meet (hm k) _).mpr ?_, ?_⟩
    · rw [fin.coe_toFinset]
    · rw [fin.coe_toFinset]
      exact Set.disjoint_left.mpr fun _ hi => sub hi k

theorem tailLinks_eq_powerset_unforced (hp : TracePresentation Set.univ K)
    (hm : HitMeetClosed (failureEdges K)) (ht : ∀ k, ∃ D, Hits (failureEdges K k) D) :
    tailLinks K = Set.powerset (unforcedVertices (failureEdges K)) :=
  Set.ext (mem_tailLinks_iff_subset_unforced hp hm ht)

/-- Taking no extra labels shows that the tail-extension operation is deflationary. -/
theorem tailLinks_subset (K : Set (Set ℕ)) : tailLinks K ⊆ K := by
  intro A h
  obtain ⟨_, h₀⟩ := h 0
  simpa using h₀ ∅ le_rfl (by simp)

/-- A hereditary subfamily of a closed family of finite supports is closed.
A limit has finite support already, so match all of it in one member. -/
theorem tailLinks_properties (hp : TracePresentation Set.univ K) :
    (∀ s ∈ tailLinks K, s.Finite) ∧ (∀ s ∈ tailLinks K, ∀ t : Set ℕ, t ⊆ s → t ∈ tailLinks K) ∧
      IsClosed {b : Branch | {i | b i = true} ∈ tailLinks K} := by
  obtain ⟨_, fin, down, hc, _⟩ := (tracePresentation_iff _ _).mp hp
  have hereditary : ∀ s ∈ tailLinks K, ∀ t : Set ℕ, t ⊆ s → t ∈ tailLinks K := by
    intro s hs t sub k
    obtain ⟨n, hn⟩ := hs k
    exact ⟨n, fun u hu late => down _ (hn u hu late) _ (Set.union_subset_union_left _ sub)⟩
  refine ⟨fun _ hs => fin _ (tailLinks_subset K hs), hereditary, isClosed_of_closure_subset ?_⟩
  intro b hb
  have sub : {b : Branch | {i | b i = true} ∈ tailLinks K} ⊆
      {b : Branch | {i | b i = true} ∈ K} := fun _ ha => tailLinks_subset K ha
  have hbK : {i | b i = true} ∈ K := closure_minimal sub hc hb
  obtain ⟨a, ha, agree⟩ := closure_iff_finite_agreement.mp hb _ (fin _ hbK)
  exact hereditary _ ha _ (fun i hi => (agree i hi).trans hi)

/-- A nonempty tail-extension family is equivalent to hitting every
finite-size threshold with a finite deletion (allowed to depend on it). -/
theorem tailLinks_nonempty_iff (hp : TracePresentation Set.univ K) :
    (tailLinks K).Nonempty ↔ ∀ k, ∃ D, Hits (failureEdges K k) D := by
  constructor
  · rintro ⟨A, ha⟩ k
    obtain ⟨D, hd, _⟩ := (mem_tailLinks_iff_disjoint_hits hp A).mp ha k
    exact ⟨D, hd⟩
  · intro h
    refine ⟨∅, (mem_tailLinks_iff_disjoint_hits hp ∅).mpr fun k => ?_⟩
    obtain ⟨D, hd⟩ := h k
    exact ⟨D, hd, (Set.disjoint_empty _).symm⟩

/-- An obstruction may be a limit edge, but the size threshold must be
chosen before taking the closure. -/
theorem notMem_tailLinks_iff_edge_limit (hp : TracePresentation Set.univ K) (A : Set ℕ) :
    A ∉ tailLinks K ↔ ∃ k, ∃ b ∈ closure (edgePatterns (failureEdges K k)), {i | b i = true} ⊆ A := by
  rw [mem_tailLinks_iff_disjoint_hits hp, not_forall]
  apply exists_congr
  intro k
  rw [← hits_all_finite_transversals_iff]
  constructor
  · intro h D hd
    have bad : ¬ Disjoint A (D : Set ℕ) := fun he => h ⟨D, hd, he⟩
    obtain ⟨i, hi, hiD⟩ := Set.not_disjoint_iff.mp bad
    exact ⟨i, hiD, hi⟩
  · rintro h ⟨D, hd, ha⟩
    obtain ⟨i, hiD, hi⟩ := h D hd
    exact Set.disjoint_left.mp ha hi hiD

end InfiniteFamilies
