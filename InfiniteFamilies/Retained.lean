import InfiniteFamilies.HitProfiles
import InfiniteFamilies.ThresholdPerm

/-! A prescribed infinite set of retained labels must contain all finite
mandatory layers. The first infinite layer, if present, cannot be distinguished
from any other infinite set by finite deletions. -/

namespace InfiniteFamilies

/-- Which sets of retained labels can support the entire deletion law?
In the unbounded case their union is forced. In the bounded case there is
freedom beyond all the finite mandatory layers. -/
theorem orderedHits_with_range_iff {H : ℕ → Set (Finset ℕ)} {w : ℕ → ℕ}
    (hmono : Monotone H) (hw : Monotone w) (W : Set ℕ) :
    (∃ σ : ℕ ↪ ℕ, OrderedHits H w σ ∧ Set.range σ = W) ↔
      BudgetMatches H w ∧ HitMeetClosed H ∧ W.Infinite ∧
        W ⊆ ⋃ k, forcedVertices (H k) ∧
        ∀ k, (forcedVertices (H k)).Finite → forcedVertices (H k) ⊆ W := by
  constructor
  · rintro ⟨σ, h, rfl⟩
    refine ⟨h.budget hw, h.meet, Set.infinite_range_of_injective σ.injective, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact Set.mem_iUnion.mpr ⟨w i, h.forced i⟩
    · intro k hf j hj
      obtain ⟨D, hd⟩ := (hf.inter_of_left (Set.range σ)).exists_finset_coe
      have hit : Hits (H k) D := (h D k).mpr fun i hi =>
        show σ i ∈ (D : Set ℕ) by
          rw [hd]
          exact ⟨forcedVertices_mono hmono hi (h.forced i), Set.mem_range_self i⟩
      have hm : j ∈ (D : Set ℕ) := hj D hit
      rw [hd] at hm
      exact hm.2
  · rintro ⟨budget, meet, hi, covers, retain⟩
    have : Infinite W := hi.to_subtype
    obtain ⟨f⟩ : Nonempty (ℕ ≃ W) := Cardinal.eq.mp
      (Cardinal.mk_nat.trans (Cardinal.mk_eq_aleph0 W).symm)
    let p := f.toEmbedding.trans (Function.Embedding.subtype (· ∈ W))
    have hr : Set.range p = W := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨i, rfl⟩
        exact (f i).property
      · intro i h
        exact ⟨f.symm ⟨i, h⟩, congrArg Subtype.val (f.apply_symm_apply ⟨i, h⟩)⟩
    let B (k : ℕ) := p ⁻¹' forcedVertices (H k)
    have mono : Monotone B := fun _ _ h => Set.preimage_mono (forcedVertices_mono hmono h)
    have full (k : ℕ) (h : (B k).Infinite) : B k = Set.univ := by
      have inf : (forcedVertices (H k)).Infinite := fun hf =>
        h (hf.preimage p.injective.injOn)
      unfold B
      rw [infinite_forcedVertices inf, Set.preimage_univ]
    have exh (i : ℕ) : ∃ k, i ∈ B k := by
      change ∃ k, p i ∈ forcedVertices (H k)
      exact Set.mem_iUnion.mp (covers (show p i ∈ W from (f i).property))
    have count (k : ℕ) : (B k).encard = {i | w i ≤ k}.encard := by
      rw [← budget.forced_count meet]
      rcases Set.finite_or_infinite (forcedVertices (H k)) with hf | hinf
      · exact Set.encard_preimage_of_injective_subset_range p.injective
          (by rw [hr]; exact retain k hf)
      · unfold B
        rw [infinite_forcedVertices hinf, Set.preimage_univ]
    obtain ⟨τ, hτ⟩ := exists_threshold_perm mono hw full exh count
    let σ := τ.toEmbedding.trans p
    have range : Set.range σ = W := by
      change Set.range (p ∘ τ) = W
      rw [Set.range_comp, τ.surjective.range_eq, Set.image_univ, hr]
    refine ⟨σ, ?_, range⟩
    intro D k
    rw [hits_iff_forced_of_meet (meet k)]
    constructor
    · exact fun hs i h => hs ((hτ k i).mpr h)
    · intro hall
      rcases Set.finite_or_infinite (forcedVertices (H k)) with hf | hinf
      · intro j hj
        obtain ⟨i, rfl⟩ := (show j ∈ Set.range σ by rw [range]; exact retain k hf hj)
        exact hall i ((hτ k i).mp hj)
      · exfalso
        apply hi
        apply D.finite_toSet.subset
        rw [← range]
        rintro _ ⟨i, rfl⟩
        apply hall i
        apply (hτ k i).mp
        change σ i ∈ forcedVertices (H k)
        rw [infinite_forcedVertices hinf]
        exact Set.mem_univ _

end InfiniteFamilies
