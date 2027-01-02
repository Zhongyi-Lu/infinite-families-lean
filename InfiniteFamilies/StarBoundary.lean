import InfiniteFamilies.StarDistance

/-! Question 6.1 of The ZOO of combinatorial Banach spaces (arXiv:2404.01733v1).
The closed span and closed convex hull assertions both fail. The center has distance
one from the closed linear span. -/
namespace InfiniteFamilies.Coordinate.StarBoundary
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {n i j : ℕ} {s t : Finset ℕ}

theorem closed_distance (f : Y) (h : f ∈ closure (↑(Submodule.span ℝ W) : Set Y)) :
    1 ≤ ‖center - f‖ := by
  have cl : IsClosed {x : Y | 1 ≤ ‖center - x‖} :=
    isClosed_le continuous_const (continuous_const.sub continuous_id).norm
  exact closure_minimal (fun x hx => obstruction x (span_misses x hx)) cl h

theorem center_norm : ‖center‖ = 1 := by
  have z := closed_distance 0 (subset_closure (Submodule.zero_mem _))
  rw [sub_zero] at z
  exact le_antisymm center_le z

theorem distance_one :
    IsLeast ((fun f => ‖center - f‖) '' (closure (↑(Submodule.span ℝ W) : Set Y))) 1 := by
  constructor
  · exact ⟨0, subset_closure (Submodule.zero_mem _), by simpa using center_norm⟩
  · rintro _ ⟨f,h,rfl⟩
    exact closed_distance f h

theorem question_6_1 :
    center ∈ Metric.closedBall (0 : Y) 1 ∧
    center ∉ closure (↑(Submodule.span ℝ W) : Set Y) ∧
    center ∉ closure (convexHull ℝ W) := by
  have out : center ∉ closure (↑(Submodule.span ℝ W) : Set Y) := by
    intro h
    have := closed_distance _ h
    rw [sub_self,norm_zero] at this
    exact one_pos.not_ge this
  have sub : convexHull ℝ W ⊆ (↑(Submodule.span ℝ W) : Set Y) :=
    convexHull_min Submodule.subset_span (Submodule.span ℝ W).convex
  exact ⟨by simpa [Metric.mem_closedBall] using center_le,out,
    fun h => out (closure_mono sub h)⟩

theorem no_component (f : Y) (h : f ∈ W) (g : Y) (hg : ‖g‖ ≤ 1)
    (a : ℝ) (p : 0 < a) (l : a ≤ 1) :
    center ≠ a • f + (1-a) • g := by
  intro e
  have m : a • f ∈ Submodule.span ℝ W :=
    Submodule.smul_mem _ _ (Submodule.subset_span h)
  have z := closed_distance _ (subset_closure m)
  rw [e,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr l)] at z
  linarith [mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr l)]

end
end InfiniteFamilies.Coordinate.StarBoundary
