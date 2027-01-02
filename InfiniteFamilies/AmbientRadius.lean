import InfiniteFamilies.AmbientGap

/-! The optimal inscribed ball and its finite-depth obstructions for a repeated normed factor. -/
namespace InfiniteFamilies.Coordinate.SequenceHull
open Finset Filter Topology
open scoped Classical
noncomputable section
open Sections
open scoped ENNReal
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {n j : ℕ} {α ε : ℝ}

theorem optimal_exists [Nontrivial X] (w : (0:X) ∈ body X) : ∃ α, Optimal X α := by
  let S := {r : ℝ | absorbs X r}
  have d : IsClosed S := by
    have e : S = ⋂ (f : X) (_ : ‖f‖ ≤ 1), {r : ℝ | r • f ∈ body X} := by
      ext r
      simp [S,absorbs]
    rw [e]
    exact isClosed_iInter fun f => isClosed_iInter fun _ =>
      (isClosed_closure (s := convexHull ℝ (atoms X))).preimage (continuous_id.smul continuous_const)
  have m : 0 ∈ S := fun _ _ => by rw [zero_smul]; exact w
  have c : IsCompact (Set.Icc 0 1 ∩ S) := isCompact_Icc.inter_right d
  obtain ⟨α,⟨⟨a,b⟩,f⟩,h⟩ := c.exists_isMaxOn
    ⟨0,⟨le_rfl,zero_le_one⟩,m⟩ continuousOn_id
  refine ⟨α,w,a,b,f,fun r u => ?_⟩
  by_cases l : r ≤ 0
  · exact l.trans a
  obtain ⟨y,h'⟩ := exists_ne (0:X)
  let x := ‖y‖⁻¹ • y
  have e : ‖x‖ = 1 := norm_smul_inv_norm h'
  have q := body_ball X (u x e.le)
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,e,mul_one,Real.norm_eq_abs] at q
  exact h ⟨⟨le_of_not_ge l,(le_abs_self r).trans q⟩,u⟩

theorem Optimal.ball (h : Optimal X α) : Metric.closedBall (0 : X) α ⊆ body X := by
  intro x m
  rw [Metric.mem_closedBall,dist_zero_right] at m
  rcases h.nonneg.eq_or_lt with z|p
  · have e := norm_le_zero_iff.mp (m.trans z.ge)
    rw [e]
    exact h.zero
  have e := h.inside (α⁻¹ • x) (by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos p,inv_mul_le_iff₀ p,mul_one]
    exact m)
  rwa [smul_inv_smul₀ p.ne'] at e

theorem Optimal.test (h : Optimal X α) (c : ℝ) :
    Metric.closedBall (0 : X) c ⊆ body X ↔ c ≤ α := by
  constructor
  · intro l
    by_cases p : c < 0
    · exact p.le.trans h.nonneg
    apply h.largest
    intro x m
    apply l
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (le_of_not_gt p)]
    exact mul_le_of_le_one_right (le_of_not_gt p) m
  exact fun e => (Metric.closedBall_subset_closedBall e).trans h.ball

theorem optimal_rows [Nontrivial X] (h : (atoms X).Nonempty) : ∃ α, Optimal (Rows X) α := by
  obtain ⟨x,m⟩ := h
  have b : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall] using m.1
  let g := pack (fun _ => x) (fun _ => b)
  have w : g ∈ atoms (Rows X) := row_extreme (fun _ => m)
  have d : (0:Rows X) ∈ body (Rows X) := by
    apply subset_closure
    have s := (convex_convexHull ℝ (atoms (Rows X))) (subset_convexHull ℝ _ w)
      (subset_convexHull ℝ _ (atom_neg w)) (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simpa using s
  obtain ⟨y,q⟩ := exists_ne (0:X)
  let z := pack (fun _ => y) (fun _ => le_rfl)
  have ne : z ≠ 0 := fun e => q (congrArg (fun f : Rows X => f 0) e)
  let _ : Nontrivial (Rows X) := ⟨⟨z,0,ne⟩⟩
  exact optimal_exists d

theorem local_gap (r : Optimal (Rows X) α) (n : ℕ) :
    ∃ x : X, ‖x‖ ≤ 1 ∧ ∀ y ∈ averages (atoms X) n,
      scale n - (α+slack n) ≤ ‖scale n • x-y‖ := by
  have p : α < α+slack n := lt_add_of_pos_right _ (by unfold slack; positivity)
  have l : α + slack n < scale n := by
    have e : slack n ≤ 1 := inv_le_one_of_one_le₀ (by simp)
    unfold scale
    linarith [r.le_one,Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨f,b,h⟩ := ambient_gap r p l
  by_contra! c
  choose y m d using fun i => c (f i) ((row_bound _ i).trans b)
  let g := pack y fun i => avg_bound (m i)
  have a : g ∈ body (Rows X) := subset_closure (avg_hull (rows_avg m))
  exact (h g a).not_ge (lp.norm_le_of_forall_le (sub_nonneg.mpr l.le) fun i => (d i).le)

end
end InfiniteFamilies.Coordinate.SequenceHull
