import InfiniteFamilies.ScaleParameters
import Mathlib.Analysis.Normed.Lp.lpSpace

/-! Bounded real sequences in the supremum norm. -/
namespace InfiniteFamilies.Coordinate.Sections
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure
variable {F : Set (Finset ℕ)} {hf : FullCover F} {P : Partition} {s : Finset ℕ}
variable {f g h : Dual.Star hf} {i j n k : ℕ} {r α c : ℝ}

open scoped ENNReal

abbrev Sequences := lp (fun _ : ℕ => ℝ) ∞

theorem seq_le (a : Sequences) (j) : |a j| ≤ ‖a‖ :=
  lp.norm_apply_le_norm (by simp : (∞ : ℝ≥0∞) ≠ 0) a j

end
end InfiniteFamilies.Coordinate.Sections
