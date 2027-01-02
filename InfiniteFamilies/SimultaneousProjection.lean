import InfiniteFamilies.CoordinateLift

/-! A simultaneous retraction for the ambient unit ball and a prescribed symmetric convex set. -/
namespace InfiniteFamilies.Coordinate.Sections
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {T : Sequences →ₗᵢ[ℝ] X} {H : Set X} {α : ℝ} {i : ℕ}


theorem projection (c : Convex ℝ H) (z : (0:X) ∈ H) (p : 0 ≤ α)
    (s : ∀ h ∈ H, -h ∈ H) (b : Metric.closedBall (0:X) α ⊆ H)
    (m : ∀ a : Sequences, ∀ h ∈ H, ‖a‖ - α ≤ ‖T a - h‖) :
    ∃ Q : X →L[ℝ] Sequences, (∀ x, ‖Q x‖ ≤ ‖x‖) ∧
      (∀ a, Q (T a) = a) ∧ Q '' H = Metric.closedBall 0 α := by
  choose L t u v using coordinate_lift c z p s m
  let R : X →ₗ[ℝ] Sequences :=
    { toFun := fun x => ⟨fun i => L i x,memℓp_infty_iff.mpr ⟨‖x‖,by
        rintro _ ⟨i,rfl⟩
        exact u i x⟩⟩
      map_add' := fun a b => by
        apply lp.ext
        funext i
        exact (L i).map_add a b
      map_smul' := fun r x => by
        apply lp.ext
        funext i
        exact (L i).map_smul r x }
  have d (x : X) : ‖R x‖ ≤ ‖x‖ :=
    lp.norm_le_of_forall_le (norm_nonneg _) fun i => u i x
  let Q := R.mkContinuous 1 fun x => by simpa using d x
  have e (a : Sequences) : Q (T a) = a := by
    apply lp.ext
    funext i
    exact t i a
  refine ⟨Q,d,e,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x,h,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact lp.norm_le_of_forall_le p fun i => v i x h
  intro a h
  refine ⟨T a,b ?_,e a⟩
  simpa [Metric.mem_closedBall] using h

theorem projection_norm {Q : X →L[ℝ] Sequences}
    (d : ∀ x, ‖Q x‖ ≤ ‖x‖) (e : ∀ a, Q (T a) = a) : ‖Q‖ = 1 := by
  refine le_antisymm (Q.opNorm_le_bound zero_le_one fun x => by simpa using d x) ?_
  have a := Q.le_opNorm (T ones)
  rw [e,LinearIsometry.norm_map] at a
  have u : 1 ≤ ‖ones‖ := by simpa [ones] using seq_le ones 0
  exact le_of_mul_le_mul_right (by simpa using a : 1 * ‖ones‖ ≤ ‖Q‖ * ‖ones‖)
    (by linarith : 0 < ‖ones‖)

end
end InfiniteFamilies.Coordinate.Sections
