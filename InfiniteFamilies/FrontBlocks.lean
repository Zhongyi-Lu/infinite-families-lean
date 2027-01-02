import InfiniteFamilies.CommonDepth

/-! The first finitely many blocks. -/
namespace InfiniteFamilies.Coordinate.SequenceHull
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections
variable {F : Set (Finset ℕ)} {hf : FullCover F} {P : Partition} {s : Finset ℕ}
variable {f g h : Dual.Star hf} {i j n k : ℕ} {r α c : ℝ}
variable {ε : ℝ}

variable {e : Dual.Star hf}

def front (P : Partition) (n : ℕ) := (range n).biUnion P.D

theorem front_mem (h : i ∈ P.D j) : i ∈ front P n ↔ j < n := by
  constructor
  · intro m
    obtain ⟨k,r,t⟩ := mem_biUnion.mp m
    rwa [show j = k by rw [← slot_eq h,slot_eq t],← mem_range]
  exact fun l => mem_biUnion.mpr ⟨j,mem_range.mpr l,h⟩

end
end InfiniteFamilies.Coordinate.SequenceHull
