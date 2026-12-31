import InfiniteFamilies.ThresholdPerm

/-! Without exhaustion, match the same sublevels on precisely the union of
their active labels, leaving out every label that occurs at no threshold. -/

namespace InfiniteFamilies

private theorem threshold_union_infinite {A : ℕ → Set ℕ} {w : ℕ → ℕ}
    (hw : Monotone w) (count : ∀ k, (A k).encard = {i | w i ≤ k}.encard) :
    (⋃ k, A k).Infinite := by
  intro h
  let n := (⋃ k, A k).ncard
  have sub : (↑(Finset.range (n + 1)) : Set ℕ) ⊆ {i | w i ≤ w n} :=
    fun _ hi => hw (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have tooLarge := (Set.encard_le_encard sub).trans
    ((count (w n)).symm.le.trans (Set.encard_le_encard (Set.subset_iUnion A (w n))))
  rw [← (Finset.finite_toSet _).cast_ncard_eq, Set.ncard_coe_finset, Finset.card_range,
    ← h.cast_ncard_eq, ENat.natCast_le_natCast] at tooLarge
  exact Nat.not_succ_le_self n tooLarge

/-- The finite thresholds determine all indexed labels if w is unbounded.
For bounded w the first infinite sublevel is full, so the range is all ℕ. -/
theorem exists_threshold_embedding {A : ℕ → Set ℕ} {w : ℕ → ℕ}
    (ha : Monotone A) (hw : Monotone w)
    (full : ∀ k, (A k).Infinite → A k = Set.univ)
    (count : ∀ k, (A k).encard = {i | w i ≤ k}.encard) :
    ∃ σ : ℕ ↪ ℕ, (∀ k, σ '' {i | w i ≤ k} = A k) ∧ Set.range σ = ⋃ k, A k := by
  let U := ⋃ k, A k
  have : Infinite U := (threshold_union_infinite hw count).to_subtype
  obtain ⟨f⟩ : Nonempty (ℕ ≃ U) := Cardinal.eq.mp (Cardinal.mk_nat.trans
    (Cardinal.mk_eq_aleph0 U).symm)
  let p := f.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
  have hr : Set.range p = U := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨i, rfl⟩
      exact (f i).property
    · intro i hi
      exact ⟨f.symm ⟨i, hi⟩, congrArg Subtype.val (f.apply_symm_apply ⟨i, hi⟩)⟩
  let B (k : ℕ) := p ⁻¹' A k
  have sub (k : ℕ) : A k ⊆ Set.range p := hr.symm ▸ Set.subset_iUnion A k
  have eq (k : ℕ) : (B k).encard = (A k).encard :=
    Set.encard_preimage_of_injective_subset_range p.injective (sub k)
  have mono : Monotone B := fun _ _ h => Set.preimage_mono (ha h)
  have all (k : ℕ) (hi : (B k).Infinite) : B k = Set.univ := by
    have hi' := Set.encard_eq_top_iff.mp ((eq k).symm.trans (Set.encard_eq_top hi))
    unfold B
    rw [full k hi', Set.preimage_univ]
  have exhaust (i : ℕ) : ∃ k, i ∈ B k := by
    change ∃ k, p i ∈ A k
    exact Set.mem_iUnion.mp (show p i ∈ U from (f i).property)
  obtain ⟨τ, hτ⟩ := exists_threshold_perm mono hw all exhaust (fun k => (eq k).trans (count k))
  refine ⟨τ.toEmbedding.trans p, fun k => ?_, ?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨i, hi, rfl⟩
      exact (hτ k i).mpr hi
    · intro j hj
      obtain ⟨i, rfl⟩ := sub k hj
      exact ⟨τ.symm i, (hτ k _).mp (by rw [τ.apply_symm_apply]; exact hj),
        congrArg p (τ.apply_symm_apply i)⟩
  · change Set.range (p ∘ τ) = U
    rw [Set.range_comp, τ.surjective.range_eq, Set.image_univ, hr]

end InfiniteFamilies
