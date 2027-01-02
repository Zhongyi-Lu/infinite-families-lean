import InfiniteFamilies.FiniteAgreement

/-! Attainment of the centered inradius in the operator norm. -/
namespace InfiniteFamilies.Coordinate.Sections
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure
variable {F : Set (Finset ℕ)} {hf : FullCover F} {P : Partition} {s : Finset ℕ}
variable {f g h : Dual.Star hf} {i j n k : ℕ} {r α c : ℝ}

def fits (hf : FullCover F) (r : ℝ) := ∀ f : Dual.Star hf, ‖f‖ ≤ 1 → r • f ∈ hull hf

structure Radius (hf : FullCover F) (α : ℝ) : Prop where
  nonneg : 0 ≤ α
  le_one : α ≤ 1
  inside : fits hf α
  largest : ∀ r, fits hf r → r ≤ α

theorem radius_exists (hf : FullCover F) : ∃ α, Radius hf α := by
  let S := {r : ℝ | fits hf r}
  have d : IsClosed S := by
    have e : S = ⋂ (f : Dual.Star hf) (_ : ‖f‖ ≤ 1), {r : ℝ | r • f ∈ hull hf} := by
      ext r
      simp [S,fits]
    rw [e]
    exact isClosed_iInter fun f => isClosed_iInter fun _ =>
      (isClosed_closure (s := convexHull ℝ (W hf))).preimage (continuous_id.smul continuous_const)
  have m : 0 ∈ S := fun _ _ => by rw [zero_smul]; exact zero_hull hf
  have c : IsCompact (Set.Icc 0 1 ∩ S) := isCompact_Icc.inter_right d
  obtain ⟨α,⟨⟨a,b⟩,f⟩,h⟩ := c.exists_isMaxOn
    ⟨0,⟨le_rfl,zero_le_one⟩,m⟩ continuousOn_id
  refine ⟨α,a,b,f,fun r u => ?_⟩
  by_cases l : r ≤ 0
  · exact l.trans a
  obtain ⟨x,e⟩ := one_norm hf
  have q := hull_ball hf (u x e.le)
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,e,mul_one,Real.norm_eq_abs] at q
  exact h ⟨⟨le_of_not_ge l,(le_abs_self r).trans q⟩,u⟩

theorem Radius.ball (h : Radius hf α) : Metric.closedBall (0 : Dual.Star hf) α ⊆ hull hf := by
  intro x m
  rw [Metric.mem_closedBall,dist_zero_right] at m
  rcases h.nonneg.eq_or_lt with z|p
  · have e := norm_le_zero_iff.mp (m.trans z.ge)
    rw [e]
    exact zero_hull _
  have e := h.inside (α⁻¹ • x) (by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos p,inv_mul_le_iff₀ p,mul_one]
    exact m)
  rwa [smul_inv_smul₀ p.ne'] at e

end
end InfiniteFamilies.Coordinate.Sections
