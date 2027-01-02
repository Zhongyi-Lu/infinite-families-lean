import InfiniteFamilies.BallAtoms

/-! The norm-closed convex hull of the extreme points. -/
namespace InfiniteFamilies.Coordinate.SequenceHull
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections
variable {F : Set (Finset ℕ)} {hf : FullCover F} {P : Partition} {s : Finset ℕ}
variable {f g h : Dual.Star hf} {i j n k : ℕ} {r α c : ℝ}
variable {ε : ℝ}
variable {e : Dual.Star hf} {a b : ℝ}

def body (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  closure (convexHull ℝ (atoms X))

theorem body_ball (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    body X ⊆ Metric.closedBall (0:X) 1 :=
  closure_minimal (convexHull_min (fun _ m => m.1) (convex_closedBall _ _)) Metric.isClosed_closedBall

end
end InfiniteFamilies.Coordinate.SequenceHull
