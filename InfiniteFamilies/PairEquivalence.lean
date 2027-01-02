import InfiniteFamilies.PairSynthesis

/-! A continuous linear equivalence with explicit operator norm distortion. Completeness and separability of the new factor. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

def NearCZero (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (η : ℝ) :=
  ∃ A : V ≃L[ℝ] nulls,
    ‖A.toContinuousLinearMap‖ * ‖A.symm.toContinuousLinearMap‖ < 1 + η

variable {B η : ℝ}

def ident (u : FloorBound S B) : X S ≃L[ℝ] nulls :=
  let e : X S ≃ₗ[ℝ] nulls := LinearEquiv.ofBijective (encode S) ⟨encode_injective S,encode_onto u⟩
  { e with
    continuous_toFun := ((encode S).mkContinuous _ encode_le).continuous
    continuous_invFun := (e.symm.toLinearMap.mkContinuous B (fun y => by
      have t := inverse_bound u (e.symm y)
      change ‖e.symm y‖ ≤ B * ‖e (e.symm y)‖ at t
      rwa [e.apply_symm_apply] at t)).continuous }

theorem complete (u : FloorBound S B) : CompleteSpace (X S) := by
  exact (completeSpace_congr (e := (ident u).toLinearEquiv.toEquiv)
    (ident u).isUniformEmbedding).mpr nulls_complete

theorem distortion (u : FloorBound S B) (d : (1+S.c)*B < 1+η) : NearCZero (X S) η := by
  let A := ident u
  have a : ‖A.toContinuousLinearMap‖ ≤ 1+S.c :=
    A.toContinuousLinearMap.opNorm_le_bound (by linarith [S.pos]) encode_le
  have b : ‖A.symm.toContinuousLinearMap‖ ≤ B := by
    refine A.symm.toContinuousLinearMap.opNorm_le_bound u.pos.le fun y => ?_
    have t := inverse_bound u (A.symm y)
    change ‖A.symm y‖ ≤ B * ‖A (A.symm y)‖ at t
    rwa [A.apply_symm_apply] at t
  exact ⟨A,lt_of_le_of_lt (mul_le_mul a b A.symm.toContinuousLinearMap.opNorm_nonneg (by linarith [S.pos])) d⟩

theorem separable (S : Model) : TopologicalSpace.SeparableSpace (X S) := by
  let L := Submodule.span ℝ (atoms (X S))
  have v : body (X S) ⊆ closure (L : Set (X S)) :=
    closure_mono (convexHull_min Submodule.subset_span L.convex)
  rw [generated] at v
  have u : TopologicalSpace.IsSeparable (L : Set (X S)) := (countable_atoms S).isSeparable.span
  apply TopologicalSpace.isSeparable_univ_iff.mp
  apply u.closure.mono
  intro x _
  change x ∈ L.topologicalClosure
  by_cases a : x = 0
  · rw [a]; exact Submodule.zero_mem _
  have b : ‖x‖⁻¹ • x ∈ L.topologicalClosure := v (by
    rw [Metric.mem_closedBall,dist_zero_right]; exact (norm_smul_inv_norm a).le)
  simpa only [smul_inv_smul₀ (norm_ne_zero_iff.mpr a)] using L.topologicalClosure.smul_mem ‖x‖ b

end
end InfiniteFamilies.Coordinate.OrderedPairs
