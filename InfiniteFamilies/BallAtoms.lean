import InfiniteFamilies.EqualAverages

/-! Extreme points of the closed unit ball. -/
namespace InfiniteFamilies.Coordinate.SequenceHull
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections
variable {F : Set (Finset ℕ)} {hf : FullCover F} {P : Partition} {s : Finset ℕ}
variable {f g h : Dual.Star hf} {i j n k : ℕ} {r α c : ℝ}
variable {ε : ℝ}
variable {e : Dual.Star hf} {a b : ℝ}

def atoms (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  (Metric.closedBall (0:X) 1).extremePoints ℝ

end
end InfiniteFamilies.Coordinate.SequenceHull
