import InfiniteFamilies.Embedding

/-! A Schreier-type constraint given by finite forbidden patterns. -/

namespace InfiniteFamilies

/-- For monotone g, a nonempty finite s passes exactly when its size is at most
g(min s). Defining the constraint on all finite subsets also rules out infinite s. -/
def capacityFamily (g : ℕ → ℕ) : Set (Set ℕ) :=
  {s | ∀ t : Finset ℕ, (t : Set ℕ) ⊆ s → ∀ i ∈ t, t.card ≤ g i}

theorem capacityFamily_finset (g : ℕ → ℕ) (t : Finset ℕ) :
    (t : Set ℕ) ∈ capacityFamily g ↔ ∀ i ∈ t, t.card ≤ g i := by
  refine ⟨fun h => h t (Set.Subset.refl _), ?_⟩
  intro h u hu i hi
  exact (Finset.card_le_card (show u ⊆ t from hu)).trans (h i (hu hi))

theorem capacityFamily_properties (g : ℕ → ℕ) :
    ∅ ∈ capacityFamily g ∧ (∀ s ∈ capacityFamily g, s.Finite) ∧
    (∀ s ∈ capacityFamily g, ∀ t : Set ℕ, t ⊆ s → t ∈ capacityFamily g) ∧
    IsClosed {b : Branch | {i | b i = true} ∈ capacityFamily g} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using (capacityFamily_finset g ∅).mpr (by simp)
  · intro s hs
    by_contra hinf
    obtain ⟨i, hi⟩ := Set.Infinite.nonempty hinf
    obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (g i + 1)
    have hsub : (↑(insert i t) : Set ℕ) ⊆ s := by
      rw [Finset.coe_insert]
      exact Set.insert_subset hi ht
    have hle := (Finset.card_le_card (Finset.subset_insert i t)).trans
      (hs (insert i t) hsub i (Finset.mem_insert_self _ _))
    exact Nat.not_succ_le_self _ (hcard ▸ hle)
  · exact fun _ hs _ ht t hu => hs t (hu.trans ht)
  · let P (t : Finset ℕ) : Set Branch := {b | ∀ i ∈ t, b i = true}
    have op (t : Finset ℕ) : IsOpen (P t) := by
      have eq : P t = ⋂ i ∈ t, (fun b : Branch => b i) ⁻¹' {true} := by
        ext b
        simp [P]
      rw [eq]
      exact (isClopen_biInter_finset fun i _ =>
        (isClopen_discrete {true}).preimage (continuous_apply i)).isOpen
    let bad := {t : Finset ℕ | ¬ ∀ i ∈ t, t.card ≤ g i}
    have eq : {b : Branch | {i | b i = true} ∈ capacityFamily g} =
        (⋃ t ∈ bad, P t)ᶜ := by
      ext b
      constructor
      · intro h hu
        obtain ⟨t, ht, hp⟩ := Set.mem_iUnion₂.mp hu
        exact ht (h t (fun i hi => hp i hi))
      · intro h t ht
        by_contra hb
        exact h (Set.mem_iUnion₂.mpr ⟨t, hb, fun i hi => ht hi⟩)
    rw [eq]
    exact (isOpen_biUnion fun t _ => op t).isClosed_compl

end InfiniteFamilies
