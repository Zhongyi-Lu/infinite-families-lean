import InfiniteFamilies.ColorBall

/-! Computing the inradius for the colored blocks. -/
namespace InfiniteFamilies.Coordinate.ColorStars
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure
variable {n i j k l : ℕ} {s t : Finset ℕ}

variable {r : ℕ → ℕ} {α : ℝ} {q m : ℕ}

theorem exact_ray (p : 0 ≤ α) (u : α ≤ 1) :
    ∃ f : Y (quota α), ‖f‖ = 1 ∧ ∀ c : ℝ, α ≤ c →
      IsLeast ((fun g => ‖c • f - g‖) '' hull (quota α)) (c - α) := by
  obtain ⟨f,b,h⟩ := high_center (quota α)
  have n := high_norm b h
  refine ⟨f,n,fun c l => ⟨⟨α • f,?_,?_⟩,?_⟩⟩
  · apply lower_ball p u
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg p,n,mul_one]
  · dsimp only
    rw [← sub_smul c α f,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr l),n,mul_one]
  rintro _ ⟨g,m,rfl⟩
  exact ray_lower p h c m

theorem radius_iff (p : 0 ≤ α) (u : α ≤ 1) (c : ℝ) :
    Metric.closedBall (0 : Y (quota α)) c ⊆ hull (quota α) ↔ c ≤ α := by
  constructor
  · intro sub
    by_contra! l
    obtain ⟨f,n,h⟩ := exact_ray p u
    have z : c • f ∈ hull (quota α) := sub (by
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos (lt_of_le_of_lt p l),n,mul_one])
    have e := (h c l.le).2 (show ‖c • f - c • f‖ ∈ _ from ⟨_,z,rfl⟩)
    rw [sub_self,norm_zero] at e
    linarith
  exact fun l => (Metric.closedBall_subset_closedBall l).trans (lower_ball p u)

end
end InfiniteFamilies.Coordinate.ColorStars
