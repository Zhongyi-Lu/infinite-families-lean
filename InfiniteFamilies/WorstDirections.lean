import InfiniteFamilies.SequenceCopies

/-! For any nonzero real normed factor with at least one extreme point, the optimal inradius is witnessed on a complemented isometric copy of bounded scalar sequences. -/
namespace InfiniteFamilies.Coordinate.SequenceHull
open Finset Filter Topology
open scoped Classical
noncomputable section
open Sections
open scoped ENNReal
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {n j : ℕ} {α ε : ℝ}

theorem attained_direction {T : Sequences →ₗᵢ[ℝ] X} (r : Optimal X α)
    (h : ∀ a : Sequences, ∀ x ∈ body X, ‖a‖ - α ≤ ‖T a - x‖) (a : Sequences) :
    IsLeast ((fun x => ‖T a - x‖) '' body X) (max (‖a‖-α) 0) := by
  refine ⟨?_,?_⟩
  · by_cases z : ‖a‖ ≤ α
    · refine ⟨T a,r.ball (by simpa [Metric.mem_closedBall] using z),?_⟩
      change ‖T a-T a‖ = _
      rw [sub_self,norm_zero,max_eq_right (sub_nonpos.mpr z)]
    have t := lt_of_not_ge z
    have u := r.nonneg.trans_lt t
    let w := α / ‖a‖
    have wn : 0 ≤ w := div_nonneg r.nonneg u.le
    have we : w ≤ 1 := (div_le_one u).mpr t.le
    have wz : w*‖a‖ = α := div_mul_cancel₀ _ u.ne'
    refine ⟨w • T a,r.ball ?_,?_⟩
    · rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg wn,
        LinearIsometry.norm_map,wz]
    change ‖T a - w • T a‖ = _
    rw [show T a - w • T a = (1-w) • T a by module,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr we),LinearIsometry.norm_map,sub_mul,one_mul,wz,
      max_eq_left (sub_nonneg.mpr t.le)]
  rintro _ ⟨x,hx,rfl⟩
  exact max_le (h a _ hx) (norm_nonneg _)

theorem worst_directions (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Nontrivial X] (b : (atoms X).Nonempty) :
    ∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧ (∀ t, Metric.closedBall 0 t ⊆ body (Rows X) ↔ t ≤ α) ∧
      ∃ (T : Sequences →ₗᵢ[ℝ] Rows X) (Q : Rows X →L[ℝ] Sequences),
        ‖Q‖ = 1 ∧ (∀ a, Q (T a) = a) ∧ Q '' body (Rows X) = Metric.closedBall 0 α ∧
        ∀ a, IsLeast ((fun x => ‖T a - x‖) '' body (Rows X)) (max (‖a‖-α) 0) := by
  obtain ⟨α,r⟩ := optimal_rows b
  let T := worstEmbedding r
  have h : ∀ a : Sequences, ∀ x ∈ body (Rows X), ‖a‖ - α ≤ ‖T a - x‖ :=
    fun a _ m => copies_lower r a m
  have c : Convex ℝ (body (Rows X)) := (convex_convexHull ℝ _).closure
  obtain ⟨Q,d,e,m⟩ := projection c r.zero r.nonneg (fun _ hx => body_neg hx) r.ball h
  exact ⟨α,r.nonneg,r.le_one,r.test,T,Q,projection_norm d e,e,m,attained_direction r h⟩

end
end InfiniteFamilies.Coordinate.SequenceHull
