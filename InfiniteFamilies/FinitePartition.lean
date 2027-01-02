import InfiniteFamilies.DualFaces
import InfiniteFamilies.DensityBlocks

/-! A partition of the natural numbers into finite sets. -/
namespace InfiniteFamilies.Coordinate.BlockMeasure
open Finset Filter Topology
open scoped Classical
noncomputable section

structure Partition where
  D : ℕ → Finset ℕ
  apart : Density.Apart D
  covers : ∀ i, ∃ j, i ∈ D j

variable {P : Partition} {m w v τ : ℕ → ℝ} {A T B : Set ℕ} {j : ℕ}
  {s t : Finset ℕ} {F : Set (Finset ℕ)} {a b ε δ : ℝ}

theorem unique (x : ℕ) {k : ℕ} (a : x ∈ P.D j) (b : x ∈ P.D k) : j = k := by
  by_contra n
  exact disjoint_left.mp (P.apart j k n) a b

end
end InfiniteFamilies.Coordinate.BlockMeasure
