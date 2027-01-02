import InfiniteFamilies.HilbertSigns

/-! An operator from a Hilbert space into an E-saturated space is
strictly singular when E cannot embed in the Hilbert space. -/
namespace InfiniteFamilies.Coordinate.HilbertObstruction
open Finset Filter Topology
open scoped Classical ZeroAtInfty lp RealInnerProductSpace
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

def Saturated (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ Y : Submodule ℝ X, IsClosed (Y : Set X) → ¬ Module.Finite ℝ Y →
    ∃ Z : Submodule ℝ Y, IsClosed (Z : Set Y) ∧ Nonempty (E ≃L[ℝ] Z)

def Singular (T : H →L[ℝ] X) : Prop :=
  ∀ S : Submodule ℝ H, IsClosed (S : Set H) → ¬ Module.Finite ℝ S →
    ∀ C : ℝ, 0 < C → ¬ ∀ u : S, ‖u‖ ≤ C * ‖T u‖

theorem equiv_bound (e : E ≃L[ℝ] X) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖x‖ ≤ C * ‖e x‖ := by
  let U := e.symm.toContinuousLinearMap
  refine ⟨‖U‖ + 1,by positivity,fun x => ?_⟩
  have h : U (e x) = x := e.symm_apply_apply _
  exact (congrArg norm h).symm.le.trans ((U.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))

theorem singular_of_saturated [CompleteSpace H] [CompleteSpace X] (free : HilbertFree E H)
    (sat : Saturated E X) (T : H →L[ℝ] X) : Singular T := by
  intro S closed infinite C p bd
  have : CompleteSpace S := closed.completeSpace_coe
  let U := T.comp S.subtypeL
  have anti := U.antilipschitz_of_bound (K := ⟨C,p.le⟩) bd
  have cl := anti.isClosed_range U.uniformContinuous
  let Y := LinearMap.range U.toLinearMap
  let e : S ≃L[ℝ] Y := ContinuousLinearMap.equivRange (f := U) anti.injective cl
  have big : ¬ Module.Finite ℝ Y := fun fin => infinite (Module.Finite.equiv e.symm.toLinearEquiv)
  obtain ⟨Z,_,⟨f⟩⟩ := sat Y cl big
  let L := S.subtypeL.comp (e.symm.toContinuousLinearMap.comp
    (Z.subtypeL.comp f.toContinuousLinearMap))
  obtain ⟨a,pa,ha⟩ := equiv_bound f
  obtain ⟨b,pb,hb⟩ := equiv_bound e.symm
  apply free L _ (mul_pos pa pb)
  intro x
  rw [mul_assoc]
  exact (ha x).trans (mul_le_mul_of_nonneg_left (hb (f x)) pa.le)

theorem two_infinite : ¬ Module.Finite ℝ ℓ²(ℕ,ℝ) := by
  let v (n : ℕ) : ℓ²(ℕ,ℝ) := lp.single 2 n 1
  have h : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    simp [v,lp.inner_single_left,lp.single_apply,Pi.single_apply]
  intro fin
  have := h.linearIndependent.finite
  exact not_finite ℕ

end
end InfiniteFamilies.Coordinate.HilbertObstruction
