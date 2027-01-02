import InfiniteFamilies.StarBoundary
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! Two pieces of a functional on a finite sup product. An extreme
restriction cannot use a summand annihilating a point it detects. -/
namespace InfiniteFamilies.Coordinate.StarBoundary
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {n i j : ℕ} {s t : Finset ℕ}

def ball : Set Y := Metric.closedBall 0 1

theorem mem_ball (f : Y) : f ∈ ball ↔ ‖f‖ ≤ 1 := by simp [ball,Metric.mem_closedBall]

theorem sum_bound (u v : Y) (h : ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → u x + v y ≤ 1) :
    ‖u‖ + ‖v‖ ≤ 1 := by
  have score (y : X) (hy : ‖y‖ ≤ 1) : ‖u‖ + v y ≤ 1 := by
    have a := h 0 y (by simp) hy
    rw [map_zero,zero_add] at a
    rw [← le_sub_iff_add_le]
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (sub_nonneg.mpr a)
    intro x hx
    rw [Real.norm_eq_abs,abs_le]
    have g := h (-x) y (by simp [hx]) hy
    rw [map_neg] at g
    constructor <;> linarith [h x y hx.le hy]
  have a := score 0 (by simp)
  rw [map_zero,add_zero] at a
  rw [← le_sub_iff_add_le']
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (sub_nonneg.mpr a)
  intro y hy
  have g := score (-y) (by simp [hy])
  rw [map_neg] at g
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith [score y hy.le]

theorem split_zero {f u v : Y} (h : f ∈ ball.extremePoints ℝ)
    (e : u+v = f) (l : ‖u‖ + ‖v‖ ≤ 1) (x : X) (p : f x ≠ 0) (z : u x = 0) :
    u = 0 := by
  by_contra ne
  have a : 0 < ‖u‖ := norm_pos_iff.mpr ne
  have b : 0 < 1 - ‖u‖ := by
    have g : v ≠ 0 := fun q => p (by rw [← e,q,add_zero,z])
    linarith [norm_pos_iff.mpr g]
  let r := ‖u‖⁻¹ • u
  let s := (1-‖u‖)⁻¹ • v
  have hr : r ∈ ball := by
    rw [mem_ball]
    exact (norm_smul_inv_norm ne).le
  have hs : s ∈ ball := by
    rw [mem_ball]
    unfold s
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr b),inv_mul_le_iff₀ b]
    linarith
  have m : f ∈ openSegment ℝ r s := by
    refine ⟨‖u‖,1-‖u‖,a,b,by ring,?_⟩
    unfold r s
    rw [smul_inv_smul₀ a.ne',smul_inv_smul₀ b.ne',e]
  have c := ((mem_extremePoints.mp h).2 r hr s hs m).1
  apply p
  rw [← c]
  change ‖u‖⁻¹ * u x = 0
  rw [z,mul_zero]

end
end InfiniteFamilies.Coordinate.StarBoundary
