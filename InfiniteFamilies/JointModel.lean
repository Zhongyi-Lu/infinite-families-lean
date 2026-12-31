import InfiniteFamilies.Classification
import InfiniteFamilies.Transversal
import InfiniteFamilies.BlockSpectrum

/-!
Translate between minimal nonfaces in the prescribed coordinate system and
certificates made of actual labels, retaining every individual deletion.
-/

namespace InfiniteFamilies

/-- Inclusion-minimal successful tests of length at most k. -/
def failureEdges (K : Set (Set ℕ)) (k : ℕ) : Set (Finset ℕ) :=
  minimalEdges (fun t => (t : Set ℕ) ∉ K) k

/-- For a full enumeration, a deletion blocks all short center certificates
iff its preimage meets every short minimal nonface. No labels outside the
distinguished member influence this threshold. -/
theorem hits_certificate_iff_failure {F : Branch → Set ℕ} {U : Set Branch} {z : Branch}
    {e : ℕ ↪ ℕ} (he : F z = Set.range e) (D : Finset ℕ) (k : ℕ) :
    Hits (certificateEdges F U z k) D ↔
      Hits (failureEdges (FailedTests F U e) k) (D.preimage e e.injective.injOn) := by
  apply not_iff_not.mp
  rw [certificateEdges, failureEdges, not_hits_minimalEdges_iff, not_hits_minimalEdges_iff]
  constructor
  · rintro ⟨t, hk, hd, ht, cert⟩
    rw [he] at ht
    have size : (t.preimage e e.injective.injOn).card ≤ t.card :=
      Finset.card_le_card_of_injOn e (fun _ h => Finset.mem_preimage.mp h) e.injective.injOn
    refine ⟨_, size.trans hk, Finset.disjoint_preimage hd, ?_⟩
    rintro ⟨y, hy, hsub⟩
    apply hy
    apply cert y
    intro j hj
    obtain ⟨i, rfl⟩ := ht hj
    exact hsub (Finset.mem_preimage.mpr hj)
  · rintro ⟨t, hk, hd, ht⟩
    refine ⟨t.image e, Finset.card_image_le.trans hk, ?_, ?_, ?_⟩
    · apply Finset.disjoint_left.mpr
      intro j hj hD
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.disjoint_left.mp hd hi (Finset.mem_preimage.mpr hD)
    · rw [he, Finset.coe_image]
      exact Set.image_subset_range _ _
    · intro y hy
      by_contra h
      exact ht ⟨y, h, fun _ hi => hy (Finset.mem_image_of_mem e hi)⟩

/-- No extra traces are needed to make the center control all global costs. -/
theorem realize_controlled_minimum {S : Set ℕ} {K : Set (Set ℕ)}
    (hS : S.Infinite) (hp : TracePresentation S K) :
    ∃ F z e, SpectrumModel S F z e ∧ FailedTests F {x | x 0 = false} e = K ∧
      outsidePatterns F {x | x 0 = false} e = closure (maximalPatterns K) ∧
      ∀ D k, PositiveCover F {x | x 0 = false} D k ↔
        ¬ Hits (certificateEdges F {x | x 0 = false} z k) D := by
  obtain ⟨F, z, e, hm, hk, hx, extra⟩ := realize_minimal_outside_with_separation hS hp
  exact ⟨F, z, e, hm, hk, hx, positiveCover_iff_center hm.2.2.2.1 hm.2.1.continuous extra⟩

end InfiniteFamilies
