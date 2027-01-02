import InfiniteFamilies.PairLambda

/-! Support functionals for ordered pairs and a criterion for a face to miss every extreme point. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def Misses (x : V) : Prop :=
  ∃ L : V →L[ℝ] ℝ, ‖L‖ = 1 ∧ L x = 1 ∧ ∀ e ∈ atoms V, L e < 1

theorem not_misses {x : V} (m : HasWeight x) : ¬ Misses x := by
  obtain ⟨e,u,w,d,t,p,q,rfl⟩ := m
  rintro ⟨L,h,v,l⟩
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at v
  linarith [mul_lt_of_lt_one_right p (l _ u),
    mul_le_of_le_one_right (sub_nonneg.mpr q) ((upper_eval h.le w).trans d)]

theorem continuous_test (L : V →ₗ[ℝ] ℝ) (h : ∀ y, L y ≤ ‖y‖) :
    ∃ F : V →L[ℝ] ℝ, ‖F‖ ≤ 1 ∧ ∀ y, F y = L y := by
  have v (y : V) : ‖L y‖ ≤ 1 * ‖y‖ := by
    rw [one_mul,Real.norm_eq_abs,abs_le]
    exact ⟨by simpa only [map_neg,norm_neg,neg_le] using h (-y),h y⟩
  exact ⟨L.mkContinuous 1 v,ContinuousLinearMap.opNorm_le_bound _ zero_le_one v,fun _ => rfl⟩

theorem pair_support {x : X S} (l : i < j) (h : tight x i j) :
    ∃ F : X S →L[ℝ] ℝ, ‖F‖ ≤ 1 ∧ F x = 1 ∧
      ∀ y : X S, ‖y‖ ≤ 1 → F y = 1 → tight y i j := by
  obtain ⟨_,_,p,q⟩ := block_normers S i
  obtain ⟨f,a,u⟩ := q x
  obtain ⟨_,_,r,s⟩ := block_normers S j
  obtain ⟨g,b,v⟩ := s x
  let L : X S →ₗ[ℝ] ℝ := (1 + weight S i)⁻¹ •
    (f.toLinearMap.comp (block S i) + weight S i • g.toLinearMap.comp (block S j))
  have d := add_pos zero_lt_one (wp S i)
  have eq (y : X S) : L y * (1 + weight S i) =
      f (block S i y) + weight S i * g (block S j y) := by
    change (1 + weight S i)⁻¹ * _ * _ = _
    rw [mul_comm _ (1 + weight S i),mul_inv_cancel_left₀ d.ne']
    rfl
  have z (y : X S) : L y * (1 + weight S i) ≤
      ‖block S i y‖ + weight S i * ‖block S j y‖ := by
    rw [eq]
    exact add_le_add (upper_eval (p f a) _)
      (mul_le_mul_of_nonneg_left (upper_eval (r g b) _) (wp S i).le)
  obtain ⟨F,m,t⟩ := continuous_test L (fun y =>
    (mul_le_mul_iff_left₀ d).mp ((z y).trans ((norm_pair y _).mp le_rfl i j l)))
  refine ⟨F,m,?_,?_⟩
  · rw [t,← mul_left_inj' d.ne',eq,u,v,one_mul]
    exact h
  intro y e c
  rw [t] at c
  apply le_antisymm (pair_bound e l)
  simpa only [c,one_mul] using z y

end
end InfiniteFamilies.Coordinate.OrderedPairs
