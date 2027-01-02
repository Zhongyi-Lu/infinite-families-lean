import InfiniteFamilies.BlockVertices

/-! Extreme points of the dual ball. -/
namespace InfiniteFamilies.Coordinate.Boundary
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {F : Set (Finset ℕ)} {hf : FullCover F} {s t : Finset ℕ} {i j n : ℕ}

open BlockMeasure
variable {P : Partition} {q k : ℕ} {u r : ℕ → ℕ}

def extremes (hf : FullCover F) := (Metric.closedBall (0 : Dual.Star hf) 1).extremePoints ℝ

end
end InfiniteFamilies.Coordinate.Boundary
