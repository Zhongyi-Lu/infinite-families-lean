import InfiniteFamilies.LargeLimits
import InfiniteFamilies.SelectiveLayer
import InfiniteFamilies.TailBudgetBasic

/-!
The downward closure of a nonempty set of large limits remains admissible.
Passing to it may decrease local costs. The same global budget is still
realizable because the second component can supply the difference.
-/

namespace InfiniteFamilies

variable {S : Set ℕ} {K : Set (Set ℕ)} {X : Set Branch} {w : ℕ → ℕ}

private theorem largeLimits_subset_maximal_closure (K : Set (Set ℕ)) :
    largeLimits K ⊆ closure (maximalPatterns K) :=
  fun _ h => closure_mono (show largeMaximalPatterns K 0 ⊆ maximalPatterns K
    from fun _ h => h.1) (Set.mem_iInter.mp h 0)

/-- A nonempty closed set of admissible patterns presents its hereditary
closure, whose large limits are still among the starting patterns. -/
theorem largeLimits_layerDown_subset (hS : S.Infinite) (hne : X.Nonempty)
    (hc : IsClosed X) (hs : ∀ b ∈ X,
      ({i | b i = true} : Set ℕ).Finite ∧ ({i | b i = true} : Set ℕ).ncard ∈ S) :
    TracePresentation S (layerDown X) ∧ largeLimits (layerDown X) ⊆ X := by
  obtain ⟨F, z, e, model, eq⟩ := (outsidePatterns_iff S X).mpr ⟨hS, hne, hc, hs⟩
  have generated : FailedTests F {x | x 0 = false} e = layerDown X := by
    ext s
    rw [failedTests_iff_outside, eq]
    rfl
  have openU : IsOpen {x : Branch | x 0 = false} :=
    ((isClopen_discrete {false}).preimage (continuous_apply 0)).isOpen
  refine ⟨((spectrumModel_iff_presentation S _).mp ⟨F, z, e, model, generated⟩).2, ?_⟩
  apply (largeLimits_subset_maximal_closure _).trans
  have sub := closure_maximal_subset_outside e model.2.1.continuous openU
  rwa [generated, eq] at sub

/-- All large limits have finite support of an allowed size. Their subsets
are old faces, so they impose no additional forbidden-size requirements. -/
theorem largeLimits_properties (hS : S.Infinite) (hp : TracePresentation S K)
    (hne : (largeLimits K).Nonempty) :
    IsClosed (largeLimits K) ∧ (∀ b ∈ largeLimits K,
      ({i | b i = true} : Set ℕ).Finite ∧ ({i | b i = true} : Set ℕ).ncard ∈ S) ∧
    TracePresentation S (layerDown (largeLimits K)) ∧ layerDown (largeLimits K) ⊆ K := by
  obtain ⟨_, fin, down, closed, sizes⟩ := (tracePresentation_iff _ _).mp hp
  have inc : largeLimits K ⊆ {b : Branch | {i | b i = true} ∈ K} :=
    (largeLimits_subset_maximal_closure K).trans (closure_minimal (fun _ h => h.1) closed)
  have valid : ∀ b ∈ largeLimits K, ({i | b i = true} : Set ℕ).Finite ∧
      ({i | b i = true} : Set ℕ).ncard ∈ S := fun b h =>
    ⟨fin _ (inc h), sizes b (largeLimits_subset_maximal_closure K h)⟩
  refine ⟨isClosed_largeLimits K, valid,
    (largeLimits_layerDown_subset hS hne (isClosed_largeLimits K) valid).1, ?_⟩
  rintro s ⟨b, hb, sub⟩
  exact down _ (inc hb) _ sub

/-- The same global budget can be attained after restricting the center to
the downward closure of its large limits. -/
theorem GlobalBudget.of_largeLimits (h : GlobalBudget S K w)
    (hne : (largeLimits K).Nonempty) : GlobalBudget S (layerDown (largeLimits K)) w := by
  obtain ⟨hi, hp, hw, pos, u, hu, le⟩ := (global_budget_iff _ _ _).mp h
  obtain ⟨_, _, pres, sub⟩ := largeLimits_properties hi hp hne
  obtain ⟨v, hv, _⟩ := exists_unique_failure_budget pres.univ
  exact (global_budget_iff _ _ _).mpr ⟨hi, pres, hw, pos, v, hv,
    (failure_budget_mono pres.univ hp.univ hv hu sub).trans le⟩

end InfiniteFamilies
