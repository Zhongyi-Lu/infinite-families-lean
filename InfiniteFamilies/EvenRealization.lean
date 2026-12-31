import InfiniteFamilies.EvenCore
import InfiniteFamilies.EvenLift
import InfiniteFamilies.Representation

/-! Failed tests at a distinguished point for the exact even intersection spectrum. -/

namespace InfiniteFamilies

open Topology

/-- A family obtained by taking all subsets of a continuous family of finite
even sets. Including the empty trace ensures that size zero is realized. -/
def EvenPresentation (K : Set (Set ℕ)) : Prop :=
  ∃ T : Branch → Set ℕ, (∀ i, IsClopen {x | i ∈ T x}) ∧ (∀ b, (T b).Finite) ∧
    (∀ b, Even (T b).ncard) ∧ ∅ ∈ Set.range T ∧ ∀ s, s ∈ K ↔ ∃ b, s ⊆ T b

/-- The failed tests are exactly the downward closures of continuously parametrized
finite even traces. The realizing family also attains every even intersection size. -/
theorem even_presentation_iff (K : Set (Set ℕ)) :
    EvenPresentation K ↔
    ∃ (F : Branch → Set ℕ) (z : Branch) (e : ℕ ↪ ℕ),
      IsFamily Set.univ F ∧ IsClosedEmbedding (code F) ∧
      spectrum F = Set.range (fun n : ℕ => 2*n) ∧ z 0 = false ∧ F z = Set.range e ∧
      FailedTests F {x | x 0 = false} e = K := by
  constructor
  · rintro ⟨T, hc, hf, he, h0, hK⟩
    obtain ⟨C, a, z, hz, hC, hcenter, htr, hp, hs⟩ := exists_even_core T hc hf he h0
    obtain ⟨F, e, fam, emb, hspec, hzF, htrace, _, _⟩ :=
      lift_even_core_with_trace T C a z hz hC hcenter htr hp hs
    refine ⟨F, z, e, fam, emb, hspec, hz, hzF, Set.ext fun s => ?_⟩
    rw [hK]
    constructor
    · rintro ⟨y, hy, hsub⟩
      exact ⟨fun j => y (j+1), fun i hi => (htrace y hy i).mp (hsub hi)⟩
    · rintro ⟨b, hsub⟩
      let y : Branch := fun n => Nat.casesOn n true b
      have hy : y 0 ≠ false := by change true ≠ false; decide
      exact ⟨y, hy, fun i hi => (htrace y hy i).mpr (hsub hi)⟩
  · rintro ⟨F, z, e, fam, emb, hspec, hz, hzF, rfl⟩
    let T (y : Branch) : Set ℕ := if y 0 = false then ∅ else e ⁻¹' F y
    have good (y : Branch) : (T y).Finite ∧ Even (T y).ncard := by
      by_cases hy : y 0 = false
      · simp [T, hy]
      have hne : z ≠ y := fun h => hy (h ▸ hz)
      have fin := fam.finiteInter z y hne
      have hmem : (F z ∩ F y).ncard ∈ spectrum F := ⟨z, y, hne, fin, rfl⟩
      rw [hspec] at hmem
      obtain ⟨n, hn⟩ := hmem
      have eq : e '' T y = F z ∩ F y := by
        unfold T
        rw [ite_eq_right hy, Set.image_preimage_eq_range_inter, hzF]
      rw [← eq] at fin hn
      rw [Set.ncard_image_of_injective _ e.injective] at hn
      exact ⟨(Set.finite_image_iff e.injective.injOn).mp fin, n, hn.symm.trans (two_mul n)⟩
    refine ⟨T, fun i => ?_, fun y => (good y).1, fun y => (good y).2,
      ⟨z, by simp [T, hz]⟩, fun s => ?_⟩
    · have eq : {y | i ∈ T y} =
          {y : Branch | y 0 = false}ᶜ ∩ {y | e i ∈ F y} := by
        ext y
        by_cases h : y 0 = false <;> simp [T, h]
      rw [eq]
      have hu : IsClopen {y : Branch | y 0 = false} :=
        (isClopen_discrete {false}).preimage (continuous_apply 0)
      exact hu.compl.inter ((continuous_code_iff F).mp emb.continuous (e i))
    · constructor
      · rintro ⟨y, hy, hsub⟩
        exact ⟨y, by simpa only [T, ite_eq_right (show y 0 ≠ false from hy)] using hsub⟩
      · rintro ⟨y, hsub⟩
        by_cases hy : y 0 = false
        · simp only [T, ite_eq_left hy] at hsub
          exact ⟨fun _ => true, by change true ≠ false; decide,
            hsub.trans (Set.empty_subset _)⟩
        · exact ⟨y, hy, by simpa only [T, ite_eq_right hy] using hsub⟩

end InfiniteFamilies
