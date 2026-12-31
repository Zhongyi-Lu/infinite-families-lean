import InfiniteFamilies.UnforcedFace
import InfiniteFamilies.WidthLimits

/-!
Under intersection stability of all finite transversals, the never-forced
labels form a canonical limit of arbitrarily large maximal faces whenever
each threshold admits a finite transversal. This argument is intrinsic to K.
-/

namespace InfiniteFamilies

variable {K : Set (Set ℕ)}

/-- A mandatory vertex has a finite witness outside any prescribed finite set.
A face containing the witness cannot contain the mandatory vertex itself. -/
private theorem separating_witness
    (down : ∀ s ∈ K, ∀ t : Set ℕ, t ⊆ s → t ∈ K)
    {i k : ℕ} (hi : i ∈ forcedVertices (failureEdges K k)) (G : Finset ℕ) :
    ∃ p : Finset ℕ, p.card ≤ k ∧ Disjoint p G ∧
      ∀ s ∈ K, (p : Set ℕ) ⊆ s → i ∉ s := by
  have hn : ¬ Hits (failureEdges K k) (G.erase i) :=
    fun h => Finset.notMem_erase _ _ (hi _ h)
  obtain ⟨t, hk, hd, bad⟩ := not_hits_minimalEdges_iff.mp hn
  refine ⟨t.erase i, Finset.card_erase_le.trans hk, Finset.disjoint_left.mpr ?_, ?_⟩
  · intro j hj hg
    obtain ⟨hne, hjt⟩ := Finset.mem_erase.mp hj
    exact Finset.disjoint_left.mp hd hjt (Finset.mem_erase.mpr ⟨hne, hg⟩)
  · intro s hs sub his
    apply bad
    apply down s hs
    intro j hj
    by_cases he : j = i
    · exact he.symm ▸ his
    · exact sub (Finset.mem_erase.mpr ⟨he, hj⟩)

/-- Given any size cutoff and any observation window, a maximal face can
contain every never-forced label and exclude every other label in the window. -/
theorem unforcedVertices_large_extension (hp : TracePresentation Set.univ K)
    (hm : HitMeetClosed (failureEdges K)) (ht : ∀ k, ∃ D, Hits (failureEdges K k) D)
    (N : ℕ) (D : Finset ℕ) :
    ∃ b ∈ largeMaximalPatterns K N, unforcedVertices (failureEdges K) ⊆ {i | b i = true} ∧
      ∀ i ∈ D, b i = true → i ∈ unforcedVertices (failureEdges K) := by
  classical
  obtain ⟨_, fin, down, closed, _⟩ := (tracePresentation_iff _ _).mp hp
  let U := unforcedVertices (failureEdges K)
  obtain ⟨u, hu⟩ := (unforcedVertices_finite hp hm).exists_finset_coe
  have threshold (i : ℕ) : ∃ k, i ∉ U → i ∈ forcedVertices (failureEdges K k) := by
    by_cases hi : i ∈ U
    · exact ⟨0, fun h => (h hi).elim⟩
    change ¬ ∀ k, i ∉ forcedVertices (failureEdges K k) at hi
    push Not at hi
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, fun _ => hk⟩
  choose k hk using threshold
  let B := u.card + N + ∑ i ∈ D, k i
  obtain ⟨G, hG⟩ := ht B
  have subG : forcedVertices (failureEdges K B) ⊆ (G : Set ℕ) := fun _ hf => hf G hG
  have fG := G.finite_toSet.subset subG
  have choice (i : ℕ) : ∃ p : Finset ℕ, p.card ≤ k i ∧ Disjoint p G ∧
      ∀ s ∈ K, (p : Set ℕ) ⊆ s → i ∈ s → i ∈ U := by
    by_cases hi : i ∈ U
    · exact ⟨∅, by simp, by simp, fun _ _ _ _ => hi⟩
    obtain ⟨p, hsize, hd, hex⟩ := separating_witness down (hk i hi) G
    exact ⟨p, hsize, hd, fun s hs hsub his => (hex s hs hsub his).elim⟩
  choose p hsize hdis exclude using choice
  obtain ⟨v, hv, hvN⟩ := (Set.infinite_univ.sdiff G.finite_toSet).exists_subset_card_eq N
  let t := u ∪ v ∪ D.biUnion p
  have bound : t.card ≤ B := by
    unfold t B
    rw [← hvN]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _)
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => hsize i)))
  have small : (t : Set ℕ) ∈ K := by
    apply mem_of_avoid_forced hm fG bound
    intro i hi hf
    rcases Finset.mem_union.mp hi with h | h
    · rcases Finset.mem_union.mp h with hiu | hiv
      · exact ((Set.ext_iff.mp hu i).mp hiu) B hf
      · exact (hv hiv).2 (subG hf)
    · obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp h
      exact Finset.disjoint_left.mp (hdis j) hpj (subG hf)
  obtain ⟨b, hb, extend⟩ := exists_maximal_pattern closed small
  refine ⟨b, ⟨hb, ?_⟩, ?_, ?_⟩
  · have sub : (v : Set ℕ) ⊆ {i | b i = true} := fun _ hi =>
      extend (Finset.mem_union_left _ (Finset.mem_union_right _ hi))
    rw [← hvN, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard sub (fin _ hb.1)
  · rw [← hu]
    exact fun _ hi => extend (Finset.mem_union_left _ (Finset.mem_union_left _ hi))
  · intro i hi hbi
    exact exclude i _ hb.1 (fun _ hj => extend
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hj⟩))) hbi

/-- The never-forced face is a limit at every size cutoff. -/
theorem unforcedVertices_limit (hp : TracePresentation Set.univ K)
    (hm : HitMeetClosed (failureEdges K)) (ht : ∀ k, ∃ D, Hits (failureEdges K k) D)
    (N : ℕ) :
    (unforcedVertices (failureEdges K)).boolIndicator ∈ closure (largeMaximalPatterns K N) := by
  apply closure_iff_finite_agreement.mpr
  intro D hD
  obtain ⟨b, hb, hsub, agree⟩ := unforcedVertices_large_extension hp hm ht N hD.toFinset
  refine ⟨b, hb, fun i hi => Bool.eq_iff_iff.mpr ?_⟩
  rw [← Set.mem_iff_boolIndicator]
  exact ⟨agree i (hD.mem_toFinset.mpr hi), fun h => hsub h⟩

/-- The number of never-forced labels is compulsory in every realization. -/
theorem unforcedVertices_ncard_mem_forcedSizes (hp : TracePresentation Set.univ K)
    (hm : HitMeetClosed (failureEdges K)) (ht : ∀ k, ∃ D, Hits (failureEdges K k) D) :
    (unforcedVertices (failureEdges K)).ncard ∈ forcedSizes K := by
  let U := unforcedVertices (failureEdges K)
  have sub : largeMaximalPatterns K 0 ⊆ maximalPatterns K := fun _ h => h.1
  refine ⟨U.boolIndicator, closure_mono sub (unforcedVertices_limit hp hm ht 0), ?_⟩
  rw [show {i | U.boolIndicator i = true} = U from Set.preimage_boolIndicator_true _]
  exact ⟨unforcedVertices_finite hp hm, rfl⟩

/-- The never-forced face is the common root of infinitely many maximal
faces of strictly increasing size. Each step protects the full previous union. -/
theorem unforcedVertices_delta (hp : TracePresentation Set.univ K)
    (hm : HitMeetClosed (failureEdges K)) (ht : ∀ k, ∃ D, Hits (failureEdges K k) D) :
    ∃ f : ℕ → Branch, (∀ n, f n ∈ maximalPatterns K) ∧
      StrictMono (fun n => ({i | f n i = true} : Set ℕ).ncard) ∧
      ∀ m n, m ≠ n → {i | f m i = true} ∩ {i | f n i = true} =
        unforcedVertices (failureEdges K) := by
  let U := unforcedVertices (failureEdges K)
  let supp (a : Branch) := {i | a i = true}
  let P (a : Branch) := a ∈ maximalPatterns K ∧ U ⊆ supp a
  let R (a b : Branch) := (supp a).ncard < (supp b).ncard ∧ supp a ∩ supp b = U
  have fin := ((tracePresentation_iff _ _).mp hp).2.1
  have pick (s : Finset Branch) (hs : ∀ a ∈ s, P a) : ∃ b, P b ∧ ∀ a ∈ s, R a b := by
    let D := ⋃ a ∈ (s : Set Branch), supp a
    have fd : D.Finite := s.finite_toSet.biUnion fun a ha => fin _ (hs a ha).1.1
    obtain ⟨b, ⟨hb, hsize⟩, sub, avoid⟩ :=
      unforcedVertices_large_extension hp hm ht (D.ncard+1) fd.toFinset
    refine ⟨b, ⟨hb, sub⟩, fun a ha => ?_⟩
    have ad : supp a ⊆ D := fun _ hi => Set.mem_iUnion₂.mpr ⟨a, ha, hi⟩
    exact ⟨lt_of_le_of_lt (Set.ncard_le_ncard ad fd) hsize,
      Set.Subset.antisymm (fun i hi => avoid i (fd.mem_toFinset.mpr (ad hi.1)) hi.2)
        (Set.subset_inter (hs a ha).2 sub)⟩
  obtain ⟨f, hf, pair⟩ := exists_seq_of_forall_finset_exists P R pick
  refine ⟨f, fun n => (hf n).1, fun i j hij => (pair i j hij).1, fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact (pair i j h).2
  · exact (Set.inter_comm _ _).trans (pair j i h).2

end InfiniteFamilies
