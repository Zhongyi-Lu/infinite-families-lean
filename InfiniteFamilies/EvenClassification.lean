import InfiniteFamilies.Maximal
import InfiniteFamilies.EvenCounterexample

/-! Exactly which failed-test families admit an even-spectrum realization? -/

namespace InfiniteFamilies

open Topology

/-- Every maximal failure pattern must occur as a full trace. All its limit
points must also be full traces since the family of traces is compact. -/
theorem EvenPresentation.closure_even {K : Set (Set ℕ)} (h : EvenPresentation K) :
    ∀ b ∈ closure (maximalPatterns K),
      ({i | b i = true} : Set ℕ).Finite ∧ Even ({i | b i = true} : Set ℕ).ncard := by
  obtain ⟨T, hc, hf, he, _, hT⟩ := h
  have closed := (isCompact_range ((continuous_code_iff T).mpr hc)).isClosed
  have sub : maximalPatterns K ⊆ Set.range (code T) := by
    intro b hb
    obtain ⟨x, hx⟩ := (hT _).mp hb.1
    have hxK : T x ∈ K := (hT _).mpr ⟨x, Set.Subset.refl _⟩
    have eq := Set.Subset.antisymm hx (hb.2 _ hxK hx)
    refine ⟨x, funext fun i => ?_⟩
    have hi : code T x i = true ↔ b i = true :=
      (code_true_iff T x i).trans (by rw [← eq]; rfl)
    exact Bool.eq_iff_iff.mpr hi
  intro b hb
  obtain ⟨x, rfl⟩ := closure_minimal sub closed hb
  have eq : {i | code T x i = true} = T x := Set.ext (code_true_iff T x)
  rw [eq]
  exact ⟨hf x, he x⟩

/-- The ordinary compact hereditary conditions gain one requirement when
all pairwise intersection sizes must be even: the closure of the maximal
members must consist entirely of even-sized sets. -/
theorem even_failed_tests_iff (K : Set (Set ℕ)) :
    (∃ (F : Branch → Set ℕ) (z : Branch) (e : ℕ ↪ ℕ),
      IsFamily Set.univ F ∧ IsClosedEmbedding (code F) ∧
      spectrum F = Set.range (fun n : ℕ => 2*n) ∧ z 0 = false ∧
      F z = Set.range e ∧ FailedTests F {x | x 0 = false} e = K) ↔
    (∅ ∈ K ∧ (∀ s ∈ K, s.Finite) ∧
      (∀ s ∈ K, ∀ t : Set ℕ, t ⊆ s → t ∈ K) ∧
      IsClosed {b : Branch | {i | b i = true} ∈ K} ∧
      ∀ b ∈ closure (maximalPatterns K), Even ({i | b i = true} : Set ℕ).ncard) := by
  constructor
  · intro h
    have hp := (even_presentation_iff K).mpr h
    obtain ⟨F, z, e, hf, hc, _, hz, he, rfl⟩ := h
    have hu : IsClopen {x : Branch | x 0 = false} :=
      (isClopen_discrete {false}).preimage (continuous_apply 0)
    have hn : {x : Branch | x 0 = false} ≠ Set.univ := by
      intro hh
      have : true = false := Set.eq_univ_iff_forall.mp hh (fun _ => true)
      contradiction
    obtain ⟨h0, fin, down, closed⟩ := failedTests_properties hf hc.continuous hu hz hn he
    exact ⟨h0, fin, down, closed, fun b hb => (hp.closure_even b hb).2⟩
  · rintro ⟨he, hf, hd, hc, hp⟩
    exact (even_presentation_iff K).mp (evenPresentation_of_maximal he hf hd hc hp)

/-- The same target and indexing convention admit the infinite star for the
full spectrum, while the even spectrum rules it out. -/
theorem star_spectrum_separation :
    (∃ (F : Branch → Set ℕ) (z : Branch) (e : ℕ ↪ ℕ),
      IsFamily Set.univ F ∧ IsClosedEmbedding (code F) ∧ spectrum F = Set.univ ∧
      z 0 = false ∧ F z = Set.range e ∧ FailedTests F {x | x 0 = false} e = starPatterns) ∧
    ¬ (∃ (F : Branch → Set ℕ) (z : Branch) (e : ℕ ↪ ℕ),
      IsFamily Set.univ F ∧ IsClosedEmbedding (code F) ∧
      spectrum F = Set.range (fun n : ℕ => 2*n) ∧ z 0 = false ∧
      F z = Set.range e ∧ FailedTests F {x | x 0 = false} e = starPatterns) := by
  obtain ⟨hgood, _, b, hb, hodd⟩ := star_obstruction
  constructor
  · obtain ⟨F, U, z, e, hf, hc, _, hz, _, he, rfl, hs, hK, _⟩ :=
      (trace_realization_iff starPatterns).mp hgood
    exact ⟨F, z, e, hf, hc, hs, hz, he, hK⟩
  · intro h
    exact hodd (((even_failed_tests_iff starPatterns).mp h).2.2.2.2 b hb)

end InfiniteFamilies
