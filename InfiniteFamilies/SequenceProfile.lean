import InfiniteFamilies.SequenceDepth

/-! The inradius and a norm-one retraction for bounded sequences. -/
namespace InfiniteFamilies.Coordinate.SequenceHull
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections
variable {F : Set (Finset ℕ)} {hf : FullCover F} {P : Partition} {s : Finset ℕ}
variable {f g h : Dual.Star hf} {i j n k : ℕ} {r α c : ℝ}
variable {ε : ℝ}
variable {e : Dual.Star hf} {a b : ℝ}

def Profile (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (α : ℝ) :=
  body X = Metric.closedBall 0 1 ∧
  (∀ r : ℝ, Metric.closedBall 0 r ⊆ body (Rows X) ↔ r ≤ α) ∧
  ∃ (T : Sequences →ₗᵢ[ℝ] Rows X) (Q : Rows X →L[ℝ] Sequences),
    ‖Q‖ = 1 ∧ (∀ a, Q (T a) = a) ∧ Q '' body (Rows X) = Metric.closedBall 0 α ∧
    ∀ a, IsLeast ((fun y => ‖T a - y‖) '' body (Rows X)) (max (‖a‖ - α) 0)

end
end InfiniteFamilies.Coordinate.SequenceHull
