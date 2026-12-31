import InfiniteFamilies.EvenRealization
import Mathlib.Order.Zorn
import Mathlib.Topology.MetricSpace.PiNat

/-! Maximal members and continuous generation by finite even traces. -/

namespace InfiniteFamilies

/-- Characteristic functions of the inclusion-maximal members of `K`. -/
def maximalPatterns (K : Set (Set ℕ)) : Set Branch :=
  {b | {i | b i = true} ∈ K ∧
    ∀ t ∈ K, {i | b i = true} ⊆ t → t ⊆ {i | b i = true}}

/-- Every member of a closed family extends to a maximal member. For any chain,
the closed sets of possible extensions have a common point by compactness. -/
theorem exists_maximal_pattern {K : Set (Set ℕ)}
    (hc : IsClosed {b : Branch | {i | b i = true} ∈ K}) {s : Set ℕ} (hs : s ∈ K) :
    ∃ b ∈ maximalPatterns K, s ⊆ {i | b i = true} := by
  have upper (c : Set (Set ℕ)) (hcK : c ⊆ K) (hchain : IsChain (· ⊆ ·) c)
      (hne : c.Nonempty) : ∃ t ∈ K, ∀ u ∈ c, u ⊆ t := by
    let E (u : c) : Set Branch :=
      {b | {i | b i = true} ∈ K ∧ u.val ⊆ {i | b i = true}}
    have closed (u : c) : IsClosed (E u) := by
      have eq : E u = {b : Branch | {i | b i = true} ∈ K} ∩
          ⋂ i ∈ u.val, (fun b : Branch => b i) ⁻¹' {true} := by
        ext b
        simp [E, Set.subset_def]
      rw [eq]
      exact hc.inter (isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_singleton.preimage (continuous_apply i))
    have ne (u : c) : (E u).Nonempty := by
      refine ⟨u.val.boolIndicator, ?_⟩
      have eq : {i | u.val.boolIndicator i = true} = u.val := u.val.preimage_boolIndicator_true
      change {i | u.val.boolIndicator i = true} ∈ K ∧ u.val ⊆ {i | u.val.boolIndicator i = true}
      rw [eq]
      exact ⟨hcK u.property, Set.Subset.rfl⟩
    have directed : Directed (· ⊇ ·) E := by
      intro u v
      obtain ⟨w, hw, hu, hv⟩ := hchain.directedOn _ u.property _ v.property
      exact ⟨⟨w, hw⟩, fun _ h => ⟨h.1, hu.trans h.2⟩, fun _ h => ⟨h.1, hv.trans h.2⟩⟩
    obtain ⟨a, ha⟩ := hne
    have : Nonempty c := ⟨⟨a, ha⟩⟩
    obtain ⟨b, hb⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      E directed ne (fun u => (closed u).isCompact) closed
    exact ⟨_, (Set.mem_iInter.mp hb ⟨a, ha⟩).1, fun u hu => (Set.mem_iInter.mp hb ⟨u, hu⟩).2⟩
  obtain ⟨m, hsm, hm⟩ := zorn_subset_nonempty K upper s hs
  refine ⟨m.boolIndicator, ?_, ?_⟩
  · unfold maximalPatterns
    simp only [Set.mem_ofPred_eq, show {i | m.boolIndicator i = true} = m from
      m.preimage_boolIndicator_true]
    exact ⟨hm.1, fun _ ht hmt => hm.2 ht hmt⟩
  · exact hsm.trans fun i hi => (m.mem_iff_boolIndicator i).mp hi

/-- Include the empty pattern and take the closure of the maximal patterns.
Retraction onto this closed set gives continuous generators without changing
their downward closure. -/
theorem evenPresentation_of_maximal {K : Set (Set ℕ)}
    (he : ∅ ∈ K) (hf : ∀ s ∈ K, s.Finite)
    (hd : ∀ s ∈ K, ∀ t : Set ℕ, t ⊆ s → t ∈ K)
    (hc : IsClosed {b : Branch | {i | b i = true} ∈ K})
    (hp : ∀ b ∈ closure (maximalPatterns K), Even ({i | b i = true} : Set ℕ).ncard) :
    EvenPresentation K := by
  let z : Branch := fun _ => false
  let X := insert z (closure (maximalPatterns K))
  have closed : IsClosed X := isClosed_closure.insert z
  have hz : z ∈ X := Set.mem_insert _ _
  obtain ⟨f, fix, range, cont⟩ :=
    PiNat.exists_retraction_of_isClosed (E := fun _ => Bool) closed ⟨z, hz⟩
  let T (b : Branch) : Set ℕ := {i | f b i = true}
  have inK : closure (maximalPatterns K) ⊆ {b : Branch | {i | b i = true} ∈ K} :=
    closure_minimal (fun _ h => h.1) hc
  have properties (b : Branch) : T b ∈ K ∧ Even (T b).ncard := by
    have h : f b ∈ X := range ▸ Set.mem_range_self b
    rcases h with h | h
    · have hzero : T b = ∅ := by simp [T, h, z]
      rw [hzero]
      exact ⟨he, by simp⟩
    · exact ⟨inK h, hp _ h⟩
  refine ⟨T, fun i => (isClopen_discrete {true}).preimage ((continuous_apply i).comp cont),
    fun b => hf _ (properties b).1, fun b => (properties b).2,
    ⟨z, by simp [T, fix z hz, z]⟩, fun s => ⟨?_, ?_⟩⟩
  · intro hs
    obtain ⟨b, hb, hsub⟩ := exists_maximal_pattern hc hs
    have hbX : b ∈ X := Set.mem_insert_of_mem _ (subset_closure hb)
    exact ⟨b, by unfold T; rw [fix b hbX]; exact hsub⟩
  · rintro ⟨b, hb⟩
    exact hd _ (properties b).1 _ hb

end InfiniteFamilies
