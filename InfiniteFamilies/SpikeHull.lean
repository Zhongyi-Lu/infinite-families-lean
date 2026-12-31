import InfiniteFamilies.DerivativeUnion
import InfiniteFamilies.TailSpace

/-!
Adjoin one finite maximal face at each index. The new faces approximate a
prescribed closed family X, have allowed sizes tending to infinity, and
remain incomparable with one another. Their early coordinates were already
faces of the original hereditary family.
-/

namespace InfiniteFamilies

variable {S : Set ℕ} {H : Set (Set ℕ)} {X : Set Branch}

/-- The spikes realize all and only the requested large limits. The size
assumption on X applies to limit patterns as well as to the added faces. -/
theorem spike_hull (hS : S.Infinite) (hp : TracePresentation S H) (hc : IsClosed X)
    (hx : ∀ a ∈ X, {i | a i = true} ∈ H)
    (hsize : ∀ a ∈ X, ({i | a i = true} : Set ℕ).ncard ∈ S)
    (lim : largeLimits H ⊆ X) (a : ℕ → Branch) (B : ℕ → Finset ℕ)
    (ha : ∀ n, a n ∈ X) (often : ∀ x ∈ X, ∀ r, ∃ n ≥ r, a n = x)
    (valid : ∀ n, (B n : Set ℕ) ∉ H ∧ (B n).card ∈ S ∧ n ≤ (B n).card)
    (anti : ∀ m n, m ≠ n → ¬ B m ⊆ B n)
    (agree : ∀ n, ∀ i < n, (B n : Set ℕ).boolIndicator i = a n i) :
    let K := H ∪ {s | ∃ n, s ⊆ (B n : Set ℕ)}
    TracePresentation S K ∧ largeLimits K = X ∧
      (∀ n, (B n : Set ℕ) ∩ Set.Iio n ∈ H) := by
  intro K
  obtain ⟨_, fin, down, _, _⟩ := (tracePresentation_iff _ _).mp hp
  let p := fun n => (B n : Set ℕ).boolIndicator
  have support (n) : {i | p n i = true} = (B n : Set ℕ) :=
    Set.preimage_boolIndicator_true _
  let Y := fun n => ({p n} : Set Branch)
  have near : ∀ n, ∀ b ∈ Y n, ∃ x ∈ X, ∀ i < n, b i = x i := by
    rintro n _ rfl
    exact ⟨a n, ha n, agree n⟩
  let Z := X ∪ ⋃ n, Y n
  have closed : IsClosed Z := closed_approaching_layers hc Y (fun _ => isClosed_singleton) near
  have good : ∀ b ∈ Z, ({i | b i = true} : Set ℕ).Finite ∧
      ({i | b i = true} : Set ℕ).ncard ∈ S := by
    rintro b (hb | hb)
    · exact ⟨fin _ (hx b hb), hsize b hb⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
    rw [show b = p n from hn, support, Set.ncard_coe_finset]
    exact ⟨(B n).finite_toSet, (valid n).2.1⟩
  let P := layerDown Z
  have pp : TracePresentation S P := by
    obtain ⟨F, z, e, hm, eq⟩ := (outsidePatterns_iff S Z).mpr
      ⟨hS, ⟨a 0, Or.inl (ha 0)⟩, closed, good⟩
    refine ((spectrumModel_iff_presentation S P).mp ⟨F, z, e, hm, ?_⟩).2
    ext s
    rw [failedTests_iff_outside, eq]
    rfl
  have split : K = H ∪ P := by
    ext s
    constructor
    · rintro (h | ⟨n, hs⟩)
      · exact Or.inl h
      exact Or.inr ⟨p n, Or.inr (Set.mem_iUnion.mpr ⟨n, rfl⟩), by rwa [support]⟩
    · rintro (h | ⟨b, hb | hb, hs⟩)
      · exact Or.inl h
      · exact Or.inl (down _ (hx _ hb) s hs)
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
      rw [show b = p n from hn, support] at hs
      exact Or.inr ⟨n, hs⟩
  refine ⟨by rw [split]; exact hp.union pp, Set.Subset.antisymm ?_ ?_, ?_⟩
  · rw [split]
    apply (largeLimits_union_subset H P).trans
    refine Set.union_subset lim (largeLimits_subset_of_layers hc (fun _ => Iff.rfl) ?_ near)
    intro n
    refine ⟨(B n).card, ?_⟩
    rintro b hb
    rw [show b = p n from hb, support, Set.ncard_coe_finset]
  · have maximal (n) : p n ∈ maximalPatterns K := by
      unfold maximalPatterns
      rw [Set.mem_ofPred_eq, support]
      refine ⟨Or.inr ⟨n, Set.Subset.rfl⟩, ?_⟩
      rintro t (ht | ⟨m, hm⟩) sub
      · exact ((valid n).1 (down _ ht _ sub)).elim
      by_cases h : n = m
      · exact h.symm ▸ hm
      · exact (anti n m h (sub.trans hm)).elim
    intro x h
    refine Set.mem_iInter.mpr fun N => closure_iff_finite_agreement.mpr fun D hd => ?_
    obtain ⟨m, hm⟩ := hd.exists_le
    obtain ⟨n, hn, rfl⟩ := often x h (max N (m+1))
    refine ⟨p n, ⟨maximal n, ?_⟩, fun i hi =>
      agree n i ((hm i hi).trans_lt ((le_max_right _ _).trans hn))⟩
    rw [support, Set.ncard_coe_finset]
    exact ((le_max_left _ _).trans hn).trans (valid n).2.2
  · intro n
    apply down _ (hx _ (ha n))
    intro i hi
    exact (agree n i hi.2).symm.trans (((B n : Set ℕ).mem_iff_boolIndicator i).mp hi.1)

end InfiniteFamilies
