import InfiniteFamilies.Cylinders
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff

/-! Coordinate tests for the topology of almost disjoint families. -/

namespace InfiniteFamilies

open Topology

/-- View a family of subsets of ℕ as a map into the product of discrete two-point spaces. -/
noncomputable def code (F : Branch → Set ℕ) (x : Branch) : Branch :=
  (F x).boolIndicator

theorem code_true_iff (F : Branch → Set ℕ) (x : Branch) (i : ℕ) :
    code F x i = true ↔ i ∈ F x :=
  ((F x).mem_iff_boolIndicator i).symm

theorem continuous_code_iff (F : Branch → Set ℕ) :
    Continuous (code F) ↔ ∀ i, IsClopen {x | i ∈ F x} := by
  have test (i : ℕ) : (fun x => code F x i) ⁻¹' {true} = {x | i ∈ F x} :=
    Set.ext fun x => code_true_iff F x i
  constructor
  · intro h i
    rw [← test i, ← continuous_bool_rng]
    exact (continuous_apply i).comp h
  · intro h
    apply continuous_pi
    intro i
    rw [continuous_bool_rng true, test i]
    exact h i

/-- Compactness upgrades coordinate-wise continuity to a closed embedding. -/
theorem IsFamily.closedEmbedding_iff {A : Set ℕ} {F : Branch → Set ℕ} (h : IsFamily A F) :
    IsClosedEmbedding (code F) ↔ ∀ i, IsClopen {x | i ∈ F x} := by
  constructor
  · exact fun he => (continuous_code_iff F).mp he.continuous
  · intro hc
    apply ((continuous_code_iff F).mpr hc).isClosedEmbedding
    intro x y he
    apply h.injective
    ext i
    rw [← code_true_iff, ← code_true_iff, he]

variable (e : List Bool ↪ ℕ)

/-- Labels outside the image have empty coordinate support. -/
theorem isClopen_path_test (i : ℕ) : IsClopen {x | i ∈ path e x} := by
  by_cases h : i ∈ Set.range e
  · obtain ⟨s, rfl⟩ := h
    have ht : {x | e s ∈ path e x} = cylinder s :=
      Set.ext (label_mem_path_iff e s)
    rw [ht]
    exact isClopen_cylinder _
  · have ht : {x | i ∈ path e x} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨n, hn⟩
      exact h ⟨node x n, hn⟩
    rw [ht]
    exact isClopen_empty

theorem path_closedEmbedding : IsClosedEmbedding (code (path e)) :=
  (family_of_label e (A := Set.univ) (fun _ => Set.mem_univ _)).closedEmbedding_iff.mpr
    (isClopen_path_test e)

theorem path_range_closed : IsClosed (Set.range (code (path e))) :=
  (path_closedEmbedding e).isClosed_range

noncomputable def pathHomeomorph : Branch ≃ₜ Set.range (code (path e)) :=
  (path_closedEmbedding e).isEmbedding.toHomeomorph

end InfiniteFamilies
