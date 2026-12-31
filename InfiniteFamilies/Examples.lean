import InfiniteFamilies.Spectrum
import Mathlib.Data.Nat.Pairing

/-! Statement-level checks and boundary examples, independent of the internal tree API. -/

namespace InfiniteFamilies

open Topology Cardinal

/-- Unfold all family and spectrum conditions in the main equivalence. The topology
on the sets is the one obtained by taking their binary characteristic functions. -/
theorem closed_realization_iff (S : Set ℕ) :
    (∃ F : (ℕ → Bool) → Set ℕ,
      IsClosedEmbedding (fun x => (F x).boolIndicator) ∧
      #(Set.range F) = 𝔠 ∧
      (∀ x, (F x).Infinite) ∧
      (∀ x y, x ≠ y → (F x ∩ F y).Finite) ∧
      (∀ m, m ∈ S ↔ ∃ x y, x ≠ y ∧ (F x ∩ F y).ncard = m)) ↔
    S.Infinite := by
  constructor
  · rintro ⟨F, _, _, hinf, hfin, hm⟩
    have h : IsFamily Set.univ F := ⟨fun _ => Set.subset_univ _, hinf, hfin⟩
    exact h.infinite_of_spectrum fun x y hne => (hm _).mpr ⟨x, y, hne, rfl⟩
  · intro h
    obtain ⟨F, hf, he, hc, hs⟩ := (infinite_iff_closed_spectrum S).mp h
    refine ⟨F, he, hc, hf.infinite, hf.finiteInter, ?_⟩
    intro m
    rw [← hs]
    exact ⟨fun ⟨x, y, hne, _, hxy⟩ => ⟨x, y, hne, hxy⟩,
      fun ⟨x, y, hne, hxy⟩ => ⟨x, y, hne, hf.finiteInter x y hne, hxy⟩⟩

/-- A concrete infinite spectrum containing zero. -/
theorem even_spectrum :
    ∃ F : Branch → Set ℕ, IsFamily Set.univ F ∧ IsClosedEmbedding (code F) ∧
      spectrum F = Set.range (fun n : ℕ => 2 * n) := by
  have h : Function.Injective (fun n : ℕ => 2 * n) := by
    intro m n he
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he
  obtain ⟨F, hf, he, _, hs⟩ :=
    (infinite_iff_closed_spectrum _).mp (Set.infinite_range_of_injective h)
  exact ⟨F, hf, he, hs⟩

/-- Even if all depths are seen, infinitely many distinct labels may encode the root.
In this example the encoding is a closed embedding but *every* pair shares infinitely many labels. -/
theorem closed_embedding_with_infinite_intersections (e : (ℕ × List Bool) ↪ ℕ) :
    ∃ d : ℕ → ℕ, IsClosedEmbedding (code (weightedPath e d)) ∧
      ∀ x y, (weightedPath e d x ∩ weightedPath e d y).Infinite := by
  let d : ℕ → ℕ := fun k => (Nat.unpair k).1
  refine ⟨d, (weightedPath_closedEmbedding_iff e d).mpr ?_, ?_⟩
  · intro j
    exact ⟨Nat.pair (j + 1) 0, by simp [d]⟩
  · intro x y
    have hroot (x : Branch) (k : ℕ) : e (Nat.pair 0 k, []) ∈ weightedPath e d x :=
      ⟨Nat.pair 0 k, by simp [d, node]⟩
    have hi : Function.Injective (fun k => e (Nat.pair 0 k, [])) := by
      intro i j h
      exact (Nat.pair_eq_pair.mp (congrArg Prod.fst (e.injective h))).2
    exact Set.infinite_of_injective_forall_mem hi fun k => ⟨hroot x k, hroot y k⟩

end InfiniteFamilies
