import InfiniteFamilies.Construction
import InfiniteFamilies.Hereditary

/-! Exact representation of the positive tests which an outside point can imitate. -/

namespace InfiniteFamilies

open Topology

/-- Index the labels of a member by an embedding e. A test fails to certify U
if some point outside U contains all its labels. -/
def FailedTests (F : Branch → Set ℕ) (U : Set Branch) (e : ℕ ↪ ℕ) : Set (Set ℕ) :=
  {s | ∃ y ∉ U, s ⊆ e ⁻¹' F y}

/-- In every continuous almost disjoint model the failed tests at an inside
point form a nonempty closed hereditary family of finite sets. -/
theorem failedTests_properties {F : Branch → Set ℕ} {U : Set Branch} {x : Branch}
    {e : ℕ ↪ ℕ} (hf : IsFamily Set.univ F) (hc : Continuous (code F))
    (hu : IsClopen U) (hx : x ∈ U) (hp : U ≠ Set.univ) (he : F x = Set.range e) :
    ∅ ∈ FailedTests F U e ∧ (∀ s ∈ FailedTests F U e, s.Finite) ∧
    (∀ s ∈ FailedTests F U e, ∀ t : Set ℕ, t ⊆ s → t ∈ FailedTests F U e) ∧
    IsClosed {b : Branch | {i | b i = true} ∈ FailedTests F U e} := by
  have hex : ∃ y, y ∉ U := by
    by_contra! h
    exact hp (Set.eq_univ_of_forall h)
  obtain ⟨z, hz⟩ := hex
  refine ⟨⟨z, hz, Set.empty_subset _⟩, ?_, ?_, ?_⟩
  · rintro s ⟨y, hy, hs⟩
    have hne : x ≠ y := fun h => hy (h ▸ hx)
    apply ((hf.finiteInter x y hne).preimage e.injective.injOn).subset
    intro i hi
    exact ⟨he.symm ▸ Set.mem_range_self i, hs hi⟩
  · rintro s ⟨y, hy, hs⟩ t ht
    exact ⟨y, hy, ht.trans hs⟩
  · let G (y : Branch) : Set ℕ := e ⁻¹' F y
    have hG : Continuous (code G) := (continuous_code_iff G).mpr
      (fun i => (continuous_code_iff F).mp hc (e i))
    have hfull : G x = Set.univ := by
      unfold G
      rw [he]
      exact Set.eq_univ_of_forall fun i => Set.mem_range_self i
    have hclosed := closed_bad_tests hG hu x
    simp only [hfull, Set.univ_inter] at hclosed
    exact hclosed

/-- The converse has a simultaneous optimality clause. The special point x
controls the width of the *whole* clopen for every finite set D of forbidden
labels. The other points of U can each be certified with a single label. -/
theorem trace_realization_iff (K : Set (Set ℕ)) :
    (∅ ∈ K ∧ (∀ s ∈ K, s.Finite) ∧
      (∀ s ∈ K, ∀ t : Set ℕ, t ⊆ s → t ∈ K) ∧
      IsClosed {b : Branch | {i | b i = true} ∈ K}) ↔
    ∃ (F : Branch → Set ℕ) (U : Set Branch) (x : Branch) (e : ℕ ↪ ℕ),
      IsFamily Set.univ F ∧ IsClosedEmbedding (code F) ∧
      IsClopen U ∧ x ∈ U ∧ U ≠ Set.univ ∧ F x = Set.range e ∧
      U = {b | b 0 = false} ∧ spectrum F = Set.univ ∧
      FailedTests F U e = K ∧
      ∀ D k, PositiveCover F U D k ↔ ∃ t : Finset ℕ, t.card ≤ k ∧
        (∀ i ∈ t, e i ∉ D) ∧ (t : Set ℕ) ∉ K := by
  constructor
  · rintro ⟨he, hf, hd, hc⟩
    obtain ⟨T, hT, hr⟩ := parametrize_hereditary he hd hc
    have hmem (b : Branch) : T b ∈ K := hr ▸ Set.mem_range_self b
    obtain ⟨F, U, x, e, fam, emb, hu, hx, hp, hfx, hleft, hspec, tr, cv⟩ :=
      exists_trace_model T hT (fun b => hf _ (hmem b)) (hr.symm ▸ he)
    refine ⟨F, U, x, e, fam, emb, hu, hx, hp, hfx, hleft, hspec, ?_, ?_⟩
    · ext s
      constructor
      · rintro ⟨y, hy, hs⟩
        exact hd _ (hr ▸ (tr _).mp ⟨y, hy, rfl⟩) s hs
      · intro hs
        obtain ⟨y, hy, hy'⟩ := (tr s).mpr (hr.symm ▸ hs)
        exact ⟨y, hy, hy'.ge⟩
    · intro D k
      rw [cv]
      have iff (s : Set ℕ) : (∀ b, ¬ s ⊆ T b) ↔ s ∉ K := by
        constructor
        · intro h hs
          obtain ⟨b, rfl⟩ := (show s ∈ Set.range T by rwa [hr])
          exact h b (Set.Subset.refl _)
        · exact fun h b hb => h (hd _ (hmem b) s hb)
      simp only [iff]
  · rintro ⟨F, U, x, e, hf, hc, hu, hx, hp, he, _, _, rfl, _⟩
    exact failedTests_properties hf hc.continuous hu hx hp he

end InfiniteFamilies
