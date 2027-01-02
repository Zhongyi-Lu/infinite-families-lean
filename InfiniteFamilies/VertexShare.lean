import InfiniteFamilies.ProductExtremes

/-! A lower bound for a vertex weight in finite decompositions. -/
namespace InfiniteFamilies.Coordinate.Boundary
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {F : Set (Finset ℕ)} {hf : FullCover F} {s t : Finset ℕ} {i j n : ℕ}

open BlockMeasure
variable {P : Partition} {δ : ℝ}

def share (n : ℕ) : ℝ := 1 / (1 + 3^n)

theorem share_pos (n) : 0 < share n := by unfold share; positivity

theorem share_le (n) : share n ≤ 1/2 := by
  apply one_div_le_one_div_of_le (by norm_num)
  have h : (1:ℝ) ≤ 3^n := one_le_pow₀ (by norm_num)
  linarith

end
end InfiniteFamilies.Coordinate.Boundary
