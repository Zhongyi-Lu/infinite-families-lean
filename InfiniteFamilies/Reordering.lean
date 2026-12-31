import InfiniteFamilies.HitProfiles
import InfiniteFamilies.ThresholdPerm
import InfiniteFamilies.PartialPerm
import InfiniteFamilies.JointModel

/-! A budget law can fail to describe individual deletions for two
different reasons. At some level finite transversals may not be closed
under intersections, or a required full list may miss a vertex forever. -/

namespace InfiniteFamilies

variable {H : ℕ → Set (Finset ℕ)} {w : ℕ → ℕ}

theorem failureEdges_mono (K : Set (Set ℕ)) : Monotone (failureEdges K) :=
  fun _ _ h _ ht => ⟨ht.1.trans h, ht.2⟩

/-- Reindexing a level by a permutation recovers the entire initial
segment, including the case of an infinite threshold set. -/
theorem orderedHits_perm_iff (hw : Monotone w) (σ : Equiv.Perm ℕ) :
    OrderedHits H w σ.toEmbedding ↔ HitMeetClosed H ∧
      ∀ k i, σ i ∈ forcedVertices (H k) ↔ w i ≤ k := by
  constructor
  · intro h
    refine ⟨h.meet, fun k i => ⟨fun hf => ?_, fun hi D hd => (h D k).mp hd i hi⟩⟩
    by_contra hi
    let D := (Finset.range i).image σ
    have hit : Hits (H k) D := (h D k).mpr fun j hj =>
      Finset.mem_image_of_mem σ (Finset.mem_range.mpr
        (lt_of_not_ge fun hij => hi ((hw hij).trans hj)))
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp (hf D hit)
    exact (Finset.mem_range.mp hj).ne (σ.injective he)
  · rintro ⟨hm, eq⟩ D k
    rw [hits_iff_forced_of_meet (hm k)]
    constructor
    · exact fun h i hi => h ((eq k i).mpr hi)
    · intro h j hj
      obtain ⟨i, rfl⟩ := σ.surjective j
      exact h i ((eq k i).mp hj)

/-- Full enumeration requires exhaustion, in addition to the budget
profile and closure of finite transversals under binary intersection. -/
theorem exists_ordered_perm_iff (hmono : Monotone H) (hw : Monotone w) :
    (∃ σ : Equiv.Perm ℕ, OrderedHits H w σ.toEmbedding) ↔
      BudgetMatches H w ∧ HitMeetClosed H ∧ unforcedVertices H = ∅ := by
  constructor
  · rintro ⟨σ, h⟩
    refine ⟨h.budget hw, h.meet, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
    intro j hj
    obtain ⟨i, rfl⟩ := σ.surjective j
    exact hj _ (h.forced i)
  · rintro ⟨hb, hm, he⟩
    have exh (i : ℕ) : ∃ k, i ∈ forcedVertices (H k) := by
      by_contra! hn
      exact Set.eq_empty_iff_forall_notMem.mp he i hn
    obtain ⟨σ, hs⟩ := exists_threshold_perm (forcedVertices_mono hmono) hw
      (fun _ => infinite_forcedVertices) exh (hb.forced_count hm)
    exact ⟨σ, (orderedHits_perm_iff hw σ).mpr ⟨hm, hs⟩⟩

/-- The ambiguity of the full ordering is exactly permutation inside
equal-cost classes. -/
theorem ordered_perms_iff (hw : Monotone w) {σ : Equiv.Perm ℕ}
    (h : OrderedHits H w σ.toEmbedding) (τ : Equiv.Perm ℕ) :
    OrderedHits H w τ.toEmbedding ↔
      ∃ ρ : Equiv.Perm ℕ, (∀ i, w (ρ i) = w i) ∧ τ = σ * ρ := by
  obtain ⟨hm, eq⟩ := (orderedHits_perm_iff hw σ).mp h
  rw [orderedHits_perm_iff hw τ, and_iff_right hm]
  exact threshold_perm_iff eq τ

/-- With a partial listing the exhaustion obstruction disappears. -/
theorem exists_ordered_embedding_iff (hmono : Monotone H) (hw : Monotone w) :
    (∃ σ : ℕ ↪ ℕ, OrderedHits H w σ) ↔ BudgetMatches H w ∧ HitMeetClosed H := by
  constructor
  · rintro ⟨σ, h⟩
    exact ⟨h.budget hw, h.meet⟩
  · rintro ⟨hb, hm⟩
    obtain ⟨σ, hs, _⟩ := exists_threshold_embedding (forcedVertices_mono hmono) hw
      (fun _ => infinite_forcedVertices) (hb.forced_count hm)
    refine ⟨σ, fun D k => ?_⟩
    rw [hits_iff_forced_of_meet (hm k), ← hs]
    exact ⟨fun sub i hi => sub ⟨i, hi, rfl⟩, by rintro h _ ⟨i, hi, rfl⟩; exact h i hi⟩

end InfiniteFamilies
