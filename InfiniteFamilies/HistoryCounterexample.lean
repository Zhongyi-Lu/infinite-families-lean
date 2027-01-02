import InfiniteFamilies.HistoryOperator

/-! A negative answer to Question 6.2 of The ZOO of combinatorial
Banach spaces (arXiv:2404.01733v1). Even local cardinality bounds allow
a closed Hilbert subspace in the continuous dual. -/
namespace InfiniteFamilies.Coordinate.History
open Finset Filter Topology
open scoped Classical lp
noncomputable section
variable {s t h : Finset ℕ} {i j k n N : ℕ} {x g : ℕ → ℝ} {a b : ℝ}

open HilbertObstruction

theorem embedding_bounds (a : H) :
    ‖a‖ ≤ 8 * ‖embedding a‖ ∧ ‖embedding a‖ ≤ 11 * ‖a‖ :=
  ⟨embedding_lower a,op_upper a⟩

theorem dual_copy :
    ∃ Z : Submodule ℝ (Dual.Star cover), IsClosed (Z : Set (Dual.Star cover)) ∧
      Nonempty (ℓ²(ℕ,ℝ) ≃L[ℝ] Z) := by
  have anti := embedding.antilipschitz_of_bound (K := ⟨8,by norm_num⟩) embedding_lower
  have cl := anti.isClosed_range embedding.uniformContinuous
  exact ⟨LinearMap.range embedding.toLinearMap,cl,
    ⟨ContinuousLinearMap.equivRange (f := embedding) anti.injective cl⟩⟩

theorem not_saturated : ¬ Dual.OneSaturated cover := by
  intro sat
  have h := singular_of_saturated (E := ℓ¹(ℕ,ℝ)) one_free sat embedding
  have big : ¬ Module.Finite ℝ (⊤ : Submodule ℝ H) := by
    intro fin
    exact two_infinite (Module.Finite.of_surjective Submodule.topEquiv.toLinearMap
      Submodule.topEquiv.surjective)
  exact h ⊤ isClosed_univ big 8 (by norm_num) fun a => embedding_lower a

theorem question_6_2 :
    ∃ (F : Set (Finset ℕ)) (hf : FullCover F),
      IsCompact (plot F) ∧ Dual.LocalSize F ∧ ¬ Dual.OneSaturated hf ∧
        ∃ Z : Submodule ℝ (Dual.Star hf), IsClosed (Z : Set (Dual.Star hf)) ∧
          Nonempty (ℓ²(ℕ,ℝ) ≃L[ℝ] Z) :=
  ⟨family,cover,closed.isCompact,local_size,not_saturated,dual_copy⟩

end
end InfiniteFamilies.Coordinate.History
