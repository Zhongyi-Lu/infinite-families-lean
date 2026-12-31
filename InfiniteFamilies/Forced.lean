import InfiniteFamilies.Classification
import InfiniteFamilies.DeltaRoot

/-! Which intersection sizes survive in every realization of the same tests? -/

namespace InfiniteFamilies

/-- Spectra of all closed Cantor models realizing the prescribed tests. -/
def realizableSpectra (K : Set (Set ℕ)) : Set (Set ℕ) :=
  {S | ∃ F z e, SpectrumModel S F z e ∧ FailedTests F {x | x 0 = false} e = K}

variable {K : Set (Set ℕ)}

/-- A purely combinatorial test for the sizes forced by maximal patterns:
include every maximal size and every root size of an infinite Δ-system. -/
theorem mem_forcedSizes_iff_delta (hf : ∀ s ∈ K, s.Finite)
    (hc : IsClosed {b : Branch | {i | b i = true} ∈ K}) (n : ℕ) :
    n ∈ forcedSizes K ↔ ∃ b : Branch, ({i | b i = true} : Set ℕ).ncard = n ∧
      (b ∈ maximalPatterns K ∨ ∃ f : ℕ → Branch, Function.Injective f ∧
        (∀ j, f j ∈ maximalPatterns K) ∧ ∀ j k, j ≠ k →
          {i | f j i = true} ∩ {i | f k i = true} = {i | b i = true}) := by
  constructor
  · rintro ⟨b, hb, _, he⟩
    exact ⟨b, he, (maximal_closure_iff_delta_root hf hc b).mp hb⟩
  · rintro ⟨b, he, hb⟩
    have h := (maximal_closure_iff_delta_root hf hc b).mpr hb
    have sub : closure (maximalPatterns K) ⊆ {b : Branch | {i | b i = true} ∈ K} :=
      closure_minimal (fun _ ht => ht.1) hc
    exact ⟨b, h, hf _ (sub h), he⟩

/-- Every common size is forced by a limit of maximal members. To omit one
unforced value n, realize the cofinite spectrum ℕ ∖ {n}. -/
theorem sInter_realizableSpectra (h0 : ∅ ∈ K) (hf : ∀ s ∈ K, s.Finite)
    (hd : ∀ s ∈ K, ∀ t : Set ℕ, t ⊆ s → t ∈ K)
    (hc : IsClosed {b : Branch | {i | b i = true} ∈ K}) :
    ⋂₀ realizableSpectra K = forcedSizes K := by
  apply Set.Subset.antisymm
  · intro n hn
    by_contra h
    have mem : Set.univ \ {n} ∈ realizableSpectra K := by
      refine (failed_tests_spectrum_iff _ _).mpr
        ⟨Set.infinite_univ.sdiff (Set.finite_singleton _), h0, hf, hd, hc, ?_⟩
      intro i hi
      exact ⟨Set.mem_univ _, fun he => h ((show i = n from he) ▸ hi)⟩
    exact (Set.mem_sInter.mp hn _ mem).2 (Set.mem_singleton n)
  · exact Set.subset_sInter fun S h => ((failed_tests_spectrum_iff S K).mp h).2.2.2.2.2

/-- A least global spectrum exists precisely when infinitely many sizes
are forced. An intersection of realizable spectra need not be realizable. -/
theorem least_realizable_spectrum_iff (h0 : ∅ ∈ K) (hf : ∀ s ∈ K, s.Finite)
    (hd : ∀ s ∈ K, ∀ t : Set ℕ, t ⊆ s → t ∈ K)
    (hc : IsClosed {b : Branch | {i | b i = true} ∈ K}) (S : Set ℕ) :
    IsLeast (realizableSpectra K) S ↔ S = forcedSizes K ∧ S.Infinite := by
  constructor
  · rintro ⟨hm, hmin⟩
    have h := (failed_tests_spectrum_iff S K).mp hm
    refine ⟨Set.Subset.antisymm ?_ h.2.2.2.2.2, h.1⟩
    rw [← sInter_realizableSpectra h0 hf hd hc]
    exact Set.subset_sInter fun _ hT => hmin hT
  · rintro ⟨rfl, hi⟩
    exact ⟨(failed_tests_spectrum_iff _ K).mpr ⟨hi, h0, hf, hd, hc, Set.Subset.refl _⟩,
      fun T hT => ((failed_tests_spectrum_iff T K).mp hT).2.2.2.2.2⟩

theorem blockStar_forcedSizes {d : ℕ} (hd : 2 ≤ d) :
    forcedSizes (blockStar d) = {1, d} := by
  obtain ⟨⟨he, hf, hdown, hc⟩, _⟩ := blockStar_obstruction hd
  have test (S : Set ℕ) : forcedSizes (blockStar d) ⊆ S ↔ 1 ∈ S ∧ d ∈ S := by
    rw [← blockStar_presentation_iff hd, tracePresentation_iff_forcedSizes]
    exact ⟨fun h => ⟨he, hf, hdown, hc, h⟩, fun h => h.2.2.2.2⟩
  apply Set.Subset.antisymm ((test _).mpr (by simp))
  obtain ⟨a, b⟩ := (test _).mp (Set.Subset.refl _)
  exact Set.insert_subset a (Set.singleton_subset_iff.mpr b)

/-- For triple petals, adding just the missing limit size repairs 3ℕ. -/
theorem tripleStar_repair :
    let M := Set.range (fun n : ℕ => 3*n)
    M ∉ realizableSpectra (blockStar 3) ∧ insert 1 M ∈ realizableSpectra (blockStar 3) := by
  intro M
  have hd : 2 ≤ 3 := by decide
  have hi : M.Infinite := Set.infinite_range_of_injective (by
    intro a b h
    change 3*a = 3*b at h
    omega)
  constructor
  · intro h
    obtain ⟨n, hn⟩ := ((blockStar_spectrum_iff hd M).mp h).2.1
    change 3*n = 1 at hn
    omega
  · exact (blockStar_spectrum_iff hd _).mpr
      ⟨hi.mono (Set.subset_insert _ _), Set.mem_insert _ _, Set.mem_insert_of_mem _ ⟨1, rfl⟩⟩

end InfiniteFamilies
