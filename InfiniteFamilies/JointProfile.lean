import InfiniteFamilies.Reordering
import InfiniteFamilies.Retained
import InfiniteFamilies.BudgetModel
import InfiniteFamilies.SparseWidth

/-!
Joint realization of a fixed failure family, spectrum and ordered deletion
profile. The identification E used for K is fixed. Costs are read in the
possibly different order E ∘ σ. All three data are prescribed in advance.
-/

namespace InfiniteFamilies

/-- A model with the given tests and with the point z witnessing the cost
law for every deletion. The injection σ indexes positions in K. -/
def JointWidth (S : Set ℕ) (K : Set (Set ℕ)) (w : ℕ → ℕ) (σ : ℕ ↪ ℕ) : Prop :=
  ∃ F z E, SpectrumModel S F z E ∧ FailedTests F {x | x 0 = false} E = K ∧
    (∀ D k, Hits (certificateEdges F {x | x 0 = false} z k) D ↔
      ∀ i, w i ≤ k → E (σ i) ∈ D) ∧
    (∀ D k, PositiveCover F {x | x 0 = false} D k ↔
      ∃ i, E (σ i) ∉ D ∧ w i ≤ k) ∧
    ∀ r k, RobustWidth F {x | x 0 = false} r k ↔ w r ≤ k

variable {S : Set ℕ} {K : Set (Set ℕ)} {w : ℕ → ℕ} {σ : ℕ ↪ ℕ}

theorem TracePresentation.univ (hp : TracePresentation S K) :
    TracePresentation Set.univ K := by
  obtain ⟨T, ht, hf, _, eq⟩ := hp
  exact ⟨T, ht, hf, fun _ => Set.mem_univ _, eq⟩

/-- Prescribing the permutation translates exactly to a law on the minimal
nonfaces. This criterion applies also to a non-surjective enumeration. -/
theorem jointWidth_iff (S : Set ℕ) (K : Set (Set ℕ)) (w : ℕ → ℕ) (σ : ℕ ↪ ℕ) :
    JointWidth S K w σ ↔ S.Infinite ∧ TracePresentation S K ∧
      BudgetMatches (failureEdges K) w ∧ OrderedHits (failureEdges K) w σ := by
  constructor
  · rintro ⟨F, z, E, model, hK, hit, per, rob⟩
    have control (D : Finset ℕ) (k : ℕ) :
        PositiveCover F {x | x 0 = false} D k ↔
          ¬ Hits (certificateEdges F {x | x 0 = false} z k) D := by
      rw [per, hit]
      push Not
      exact exists_congr fun _ => and_comm
    obtain ⟨hi, hp, budget⟩ := (controlled_budget_iff S K w).mp
      ⟨F, z, E, model, hK, control, rob⟩
    refine ⟨hi, hp, budget, fun D k => ?_⟩
    have h := hit (D.image E) k
    have eq : (D.image E).preimage E E.injective.injOn = D := by
      ext i
      rw [Finset.mem_preimage]
      simp
    rw [hits_certificate_iff_failure model.2.2.2.2, hK, eq] at h
    simpa using h
  · rintro ⟨hi, hp, budget, law⟩
    obtain ⟨F, z, E, model, hK, _, control⟩ := realize_controlled_minimum hi hp
    have hit (D : Finset ℕ) (k : ℕ) :
        Hits (certificateEdges F {x | x 0 = false} z k) D ↔ ∀ i, w i ≤ k → E (σ i) ∈ D := by
      rw [hits_certificate_iff_failure model.2.2.2.2, hK, law _ k]
      simp only [Finset.mem_preimage]
    have per (D : Finset ℕ) (k : ℕ) :
        PositiveCover F {x | x 0 = false} D k ↔ ∃ i, E (σ i) ∉ D ∧ w i ≤ k := by
      rw [control, hit]
      push Not
      exact exists_congr fun _ => and_comm
    exact ⟨F, z, E, model, hK, hit, per,
      robustWidth_of_deletion_law (e := σ.trans E) (budget.monotone_pos hp.univ).1 per⟩

/-- The full, order-free classification. The three hypergraph conditions
inspect only K, its prescribed cost sequence, and *finite* transversals. -/
theorem joint_permutation_iff (S : Set ℕ) (K : Set (Set ℕ)) (w : ℕ → ℕ) :
    (∃ σ : Equiv.Perm ℕ, JointWidth S K w σ.toEmbedding) ↔
      S.Infinite ∧ TracePresentation S K ∧ BudgetMatches (failureEdges K) w ∧
      HitMeetClosed (failureEdges K) ∧ unforcedVertices (failureEdges K) = ∅ := by
  constructor
  · rintro ⟨σ, h⟩
    obtain ⟨hi, hp, hb, law⟩ := (jointWidth_iff _ _ _ _).mp h
    exact ⟨hi, hp, (exists_ordered_perm_iff (failureEdges_mono K)
      (hb.monotone_pos hp.univ).1).mp ⟨σ, law⟩⟩
  · rintro ⟨hi, hp, hb, hm, he⟩
    obtain ⟨σ, law⟩ := (exists_ordered_perm_iff (failureEdges_mono K)
      (hb.monotone_pos hp.univ).1).mpr ⟨hb, hm, he⟩
    exact ⟨σ, (jointWidth_iff _ _ _ _).mpr ⟨hi, hp, hb, law⟩⟩

/-- Partial enumeration leaves exactly the meet condition in addition to
the independent spectrum and budget requirements. -/
theorem joint_embedding_iff (S : Set ℕ) (K : Set (Set ℕ)) (w : ℕ → ℕ) :
    (∃ σ : ℕ ↪ ℕ, JointWidth S K w σ) ↔
      S.Infinite ∧ TracePresentation S K ∧ BudgetMatches (failureEdges K) w ∧
      HitMeetClosed (failureEdges K) := by
  constructor
  · rintro ⟨σ, h⟩
    obtain ⟨hi, hp, hb, law⟩ := (jointWidth_iff _ _ _ _).mp h
    exact ⟨hi, hp, hb, law.meet⟩
  · rintro ⟨hi, hp, hb, hm⟩
    obtain ⟨σ, law⟩ := (exists_ordered_embedding_iff (failureEdges_mono K)
      (hb.monotone_pos hp.univ).1).mpr ⟨hb, hm⟩
    exact ⟨σ, (jointWidth_iff _ _ _ _).mpr ⟨hi, hp, hb, law⟩⟩

theorem joint_retained_iff (S : Set ℕ) (K : Set (Set ℕ)) (w : ℕ → ℕ) (W : Set ℕ) :
    (∃ σ : ℕ ↪ ℕ, JointWidth S K w σ ∧ Set.range σ = W) ↔
      S.Infinite ∧ TracePresentation S K ∧ BudgetMatches (failureEdges K) w ∧
      HitMeetClosed (failureEdges K) ∧ W.Infinite ∧
      W ⊆ ⋃ k, forcedVertices (failureEdges K k) ∧
      ∀ k, (forcedVertices (failureEdges K k)).Finite → forcedVertices (failureEdges K k) ⊆ W := by
  constructor
  · rintro ⟨σ, h, eq⟩
    obtain ⟨hi, hp, hb, law⟩ := (jointWidth_iff _ _ _ _).mp h
    exact ⟨hi, hp, (orderedHits_with_range_iff (failureEdges_mono K)
      (hb.monotone_pos hp.univ).1 W).mp ⟨σ, law, eq⟩⟩
  · rintro ⟨hi, hp, hb, ht⟩
    obtain ⟨σ, law, eq⟩ := (orderedHits_with_range_iff (failureEdges_mono K)
      (hb.monotone_pos hp.univ).1 W).mpr ⟨hb, ht⟩
    exact ⟨σ, (jointWidth_iff _ _ _ _).mpr ⟨hi, hp, hb, law⟩, eq⟩

end InfiniteFamilies
