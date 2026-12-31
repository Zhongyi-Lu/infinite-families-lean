import InfiniteFamilies.Coordinates
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset

/-!
Pad every finite overlap to a size in an arbitrary infinite spectrum.
For each finite conjunction of labels, add a finite number of copies of
that conjunction. The empty conjunction can correct a zero overlap too.
-/

namespace InfiniteFamilies

/-- Once the proper subsets have been assigned weights, only the weight
of the set itself remains to be chosen for its own cardinality constraint. -/
private theorem exists_padding_weights {S : Set ℕ} (hS : S.Infinite) :
    ∃ w : Finset ℕ → ℕ, ∀ t : Finset ℕ, t.card + (∑ u ∈ t.powerset, w u) ∈ S := by
  have addend (n : ℕ) : ∃ k, n + k ∈ S := by
    obtain ⟨m, hm, hnm⟩ := hS.exists_gt n
    exact ⟨m - n, by rwa [Nat.add_sub_of_le hnm.le]⟩
  choose bump hbump using addend
  let step (t : Finset ℕ) (prev : ∀ u : Finset ℕ, u ⊂ t → ℕ) :=
    bump (t.card + ∑ u ∈ (t.powerset.erase t).attach, prev u.val
      (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.mem_powerset.mp (Finset.mem_erase.mp u.property).2,
          (Finset.mem_erase.mp u.property).1⟩))
  let w (t : Finset ℕ) := Finset.strongInductionOn (p := fun _ => ℕ) t step
  refine ⟨w, fun t => ?_⟩
  have hw : w t = bump (t.card + ∑ u ∈ t.powerset.erase t, w u) := by
    rw [← Finset.sum_attach]
    exact Finset.strongInductionOn_eq (p := fun _ => ℕ) t step
  rw [← Finset.sum_erase_add t.powerset w (Finset.mem_powerset.mpr (Finset.Subset.refl t)),
    ← Nat.add_assoc, hw]
  exact hbump _

/-- The new coordinates are clopen tests. Whenever two rows of `R` have
finite intersection, the added overlap is finite and the sum lies in `S`. -/
theorem exists_spectrum_padding {S : Set ℕ} (hS : S.Infinite) (R : Branch → Set ℕ)
    (hc : ClopenTests R) :
    ∃ P : Branch → Set ℕ, ClopenTests P ∧ ∀ x y, (R x ∩ R y).Finite →
      (P x ∩ P y).Finite ∧ (R x ∩ R y).ncard + (P x ∩ P y).ncard ∈ S := by
  obtain ⟨w, hw⟩ := exists_padding_weights hS
  obtain ⟨enc, hinj⟩ := Countable.exists_injective_nat (Σ _ : Finset ℕ, ℕ)
  let P (x : Branch) := enc '' {z | (z.1 : Set ℕ) ⊆ R x ∧ z.2 < w z.1}
  refine ⟨P, fun i => ?_, fun x y hxy => ?_⟩
  · rcases Set.eq_empty_or_nonempty {x | i ∈ P x} with h | ⟨x, z, hz, rfl⟩
    · rw [h]
      exact isClopen_empty
    have eq : {y | enc z ∈ P y} = ⋂ j ∈ z.1, {y | j ∈ R y} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · rintro ⟨a, ha, he⟩
        exact hinj he ▸ fun j hj => ha.1 hj
      · exact fun h => ⟨z, ⟨fun j hj => h j hj, hz.2⟩, rfl⟩
    rw [eq]
    exact isClopen_biInter_finset fun j _ => hc j
  · let t := hxy.toFinset
    let labels : Finset (Σ _ : Finset ℕ, ℕ) := t.powerset.sigma fun u => Finset.range (w u)
    have eq : P x ∩ P y = enc '' (labels : Set (Σ _ : Finset ℕ, ℕ)) := by
      unfold P
      rw [← Set.image_inter hinj]
      apply congrArg (Set.image enc)
      ext z
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe, labels, Finset.mem_sigma,
        Finset.mem_powerset, Finset.mem_range, ← Finset.coe_subset, t, hxy.coe_toFinset,
        Set.subset_inter_iff]
      tauto
    rw [eq, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset,
      Set.ncard_eq_toFinset_card _ hxy, show labels.card = ∑ u ∈ t.powerset, w u by
        simp [labels, Finset.card_sigma]]
    exact ⟨labels.finite_toSet.image enc, hw t⟩

end InfiniteFamilies
