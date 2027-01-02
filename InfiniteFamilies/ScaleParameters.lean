import InfiniteFamilies.BlockTests

/-! Scales for approximating the inradius. -/
namespace InfiniteFamilies.Coordinate.Sections
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure
variable {F : Set (Finset ℕ)} {hf : FullCover F} {P : Partition} {s : Finset ℕ}
variable {f g h : Dual.Star hf} {i j n k : ℕ} {r α c : ℝ}

variable {M β : ℝ}

def scale (n : ℕ) : ℝ := n+3

def slack (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹

end
end InfiniteFamilies.Coordinate.Sections
