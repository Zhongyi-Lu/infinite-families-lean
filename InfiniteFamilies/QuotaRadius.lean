import InfiniteFamilies.NullCoordinates

/-! The quota construction attains the prescribed radius. -/
namespace InfiniteFamilies.Coordinate.SequenceHull
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections
variable {F : Set (Finset ℕ)} {hf : FullCover F} {P : Partition} {s : Finset ℕ}
variable {f g h : Dual.Star hf} {i j n k : ℕ} {r α c : ℝ}
variable {ε : ℝ}
variable {e : Dual.Star hf} {a b : ℝ}

theorem quota_radius (α : ℝ) (l : 0 ≤ α) (u : α ≤ 1) :
    Radius (ColorStars.cover (ColorStars.quota α)) α := by
  have h := ColorStars.radius_iff l u
  refine ⟨l,u,fun x m => (h α).mpr le_rfl ?_,fun t b => ?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg l]
    exact mul_le_of_le_one_right l m
  obtain ⟨β,d⟩ := radius_exists (ColorStars.cover (ColorStars.quota α))
  exact (d.largest t b).trans ((h β).mp d.ball)

end
end InfiniteFamilies.Coordinate.SequenceHull
