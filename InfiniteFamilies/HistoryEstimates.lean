import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecificLimits.Normed

namespace InfiniteFamilies.Coordinate.SquareBlocks
open Finset Filter Topology
open scoped Classical lp
noncomputable section

abbrev Hilbert := ℓ²(ℕ, ℝ)

theorem squares (x : Hilbert) : HasSum (fun i => |x i|^2) (‖x‖^2) := by
  simpa [Real.norm_eq_abs,Real.rpow_two] using
    lp.hasSum_norm (show 0 < (2 : ENNReal).toReal by norm_num) x

theorem square_sum_le (x : Hilbert) (d : Finset ℕ) :
    ∑ i ∈ d, |x i|^2 ≤ ‖x‖^2 :=
  ((squares x).summable.sum_le_tsum d (fun _ _ => sq_nonneg _)).trans_eq (squares x).tsum_eq

theorem rectangle_error (m : ℕ) (d : Finset ℕ) :
    ∑ j ∈ d, ((2:ℝ)^(j+m))⁻¹ ≤ 2 / 2^m := by
  have h : HasSum (fun j : ℕ => (1 / (2:ℝ))^j) 2 := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) using 1
    norm_num
  have a := (h.summable.sum_le_tsum d (fun i _ => by positivity)).trans_eq h.tsum_eq
  apply le_trans _ (div_le_div_of_nonneg_right a (by positivity : (0:ℝ) ≤ 2^m))
  rw [sum_div]
  exact le_of_eq (sum_congr rfl fun i _ => by rw [pow_add,div_pow,one_pow];field_simp)

end
end InfiniteFamilies.Coordinate.SquareBlocks
