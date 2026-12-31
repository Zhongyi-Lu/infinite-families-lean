import InfiniteFamilies.Branches
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.SetTheory.Cardinal.Continuum

/-! Continuum-sized families and a countability obstruction for bounded intersections. -/

namespace InfiniteFamilies

open Cardinal

theorem mk_branch : #Branch = 𝔠 := by
  simp [Branch]

/-- The range has the size of the binary sequence space, independently of the base set. -/
theorem IsFamily.mk_range {A : Set ℕ} {F : Branch → Set ℕ} (h : IsFamily A F) :
    #(Set.range F) = 𝔠 :=
  (Cardinal.mk_range_eq F h.injective).trans mk_branch

/-- A sample of size k + 1 identifies its owner among all members of the family.
The finiteness condition prevents an infinite intersection from having ncard zero. -/
theorem countable_of_bounded_inter {𝒜 : Set (Set ℕ)} {k : ℕ}
    (hinf : ∀ s ∈ 𝒜, s.Infinite)
    (hp : 𝒜.Pairwise fun s t => (s ∩ t).Finite ∧ (s ∩ t).ncard ≤ k) :
    𝒜.Countable := by
  obtain ⟨sample, hs⟩ := Classical.axiomOfChoice fun s : 𝒜 =>
    (hinf s.val s.property).exists_subset_card_eq (k + 1)
  apply Set.countable_coe_iff.mp
  apply Function.Injective.countable (f := sample)
  intro s t heq
  apply Subtype.ext
  by_contra hne
  obtain ⟨hfin, hle⟩ := hp s.property t.property hne
  have hsub : (sample s : Set ℕ) ⊆ s.val ∩ t.val :=
    Set.subset_inter (hs s).1 (by rw [heq]; exact (hs t).1)
  have h := (Set.ncard_le_ncard hsub hfin).trans hle
  rw [Set.ncard_coe_finset, (hs s).2] at h
  exact Nat.not_succ_le_self k h

/-- No finite set of intersection sizes, even the empty set, can suffice. -/
theorem infinite_of_continuum {𝒜 : Set (Set ℕ)} {S : Set ℕ} (hcard : #𝒜 = 𝔠)
    (hinf : ∀ s ∈ 𝒜, s.Infinite)
    (hp : 𝒜.Pairwise fun s t => (s ∩ t).Finite ∧ (s ∩ t).ncard ∈ S) :
    S.Infinite := by
  intro hS
  obtain ⟨k, hk⟩ := Set.Finite.bddAbove hS
  have hc : 𝒜.Countable := by
    apply countable_of_bounded_inter (k := k) hinf
    intro s hs t ht hne
    obtain ⟨hfin, hmem⟩ := hp hs ht hne
    exact ⟨hfin, hk hmem⟩
  have hle := Cardinal.le_aleph0_iff_set_countable.mpr hc
  rw [hcard] at hle
  exact Cardinal.aleph0_lt_continuum.not_ge hle

/-- The necessary condition for a prescribed set of sizes, in the branch-indexed form. -/
theorem IsFamily.infinite_of_spectrum {A S : Set ℕ} {F : Branch → Set ℕ} (h : IsFamily A F)
    (hs : ∀ x y, x ≠ y → (F x ∩ F y).ncard ∈ S) : S.Infinite := by
  apply infinite_of_continuum h.mk_range
  · rintro _ ⟨x, rfl⟩
    exact h.infinite x
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
    have hxy : x ≠ y := fun heq => hne (congrArg F heq)
    exact ⟨h.finiteInter x y hxy, hs x y hxy⟩

end InfiniteFamilies
