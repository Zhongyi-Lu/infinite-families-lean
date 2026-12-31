import InfiniteFamilies.JointLimits

/-!
Varying the spectrum with the three derivative families, the space of
large limits and the global deletion profile all held fixed. Once one
spectrum is possible, the supports of the large limits determine all
compulsory sizes.
-/

namespace InfiniteFamilies

/-- Sizes read from the prescribed limit space. Compatibility guarantees
that every support in this definition is finite. -/
def limitSizes (X : Set Branch) : Set ℕ :=
  {n | ∃ b ∈ X, ({i | b i = true} : Set ℕ).ncard = n}

variable {S R : Set ℕ} {w : ℕ → ℕ} {X : Set Branch} {L J P : Set (Set ℕ)}

/-- All maximal members of a nonempty target and all their limits already
belong to the prescribed space. This covers every size needed by the target. -/
theorem LimitTarget.changeSpectrum (h : LimitTarget S X L) (sub : limitSizes X ⊆ R) :
    LimitTarget R X L := by
  intro hne
  obtain ⟨hp, inc⟩ := h hne
  obtain ⟨he, fin, down, closed, _⟩ := (tracePresentation_iff _ _).mp hp
  exact ⟨(tracePresentation_iff _ _).mpr
    ⟨he, fin, down, closed, fun b hb => sub ⟨b, inc hb, rfl⟩⟩, inc⟩

open LimitsCompatible

theorem LimitsCompatible.limitSizes_subset (h : LimitsCompatible S w X L J P) : limitSizes X ⊆ S := by
  rintro _ ⟨b, hb, rfl⟩
  exact (h.2.2.1 b hb).2

/-- With one compatible spectrum as witness, a replacement spectrum is
possible precisely when infinite and containing every prescribed size. -/
theorem LimitsCompatible.changeSpectrum (h : LimitsCompatible S w X L J P) (R : Set ℕ) :
    LimitsCompatible R w X L J P ↔ R.Infinite ∧ limitSizes X ⊆ R := by
  constructor
  · intro hR
    exact ⟨((global_budget_iff _ _ _).mp hR.2.2.2.1).1, hR.limitSizes_subset⟩
  · rintro ⟨inf, sub⟩
    obtain ⟨hn, hc, sizes, hg, lt, jt, pt, rest⟩ := h
    have valid : ∀ b ∈ X, ({i | b i = true} : Set ℕ).Finite ∧
        ({i | b i = true} : Set ℕ).ncard ∈ R :=
      fun b hb => ⟨(sizes b hb).1, sub ⟨b, hb, rfl⟩⟩
    have pres := (largeLimits_layerDown_subset inf hn hc valid).1
    obtain ⟨_, _, budget⟩ := (global_budget_iff _ _ _).mp hg
    exact ⟨hn, hc, valid, (global_budget_iff _ _ _).mpr ⟨inf, pres, budget⟩,
      lt.changeSpectrum sub, jt.changeSpectrum sub, pt.changeSpectrum sub, rest⟩

/-- Any enlargement of a compatible spectrum remains compatible. -/
theorem LimitsCompatible.monoSpectrum (h : LimitsCompatible S w X L J P) (sub : S ⊆ R) :
    LimitsCompatible R w X L J P :=
  (h.changeSpectrum R).mpr
    ⟨((h.changeSpectrum S).mp h).1.mono sub, h.limitSizes_subset.trans sub⟩

theorem LimitsCompatible.unionSpectrum (h : LimitsCompatible S w X L J P) (R : Set ℕ) :
    LimitsCompatible (S ∪ R) w X L J P :=
  h.monoSpectrum Set.subset_union_left

/-- A nonempty union of feasible spectra is feasible. -/
theorem LimitsCompatible.sUnion_spectra {F : Set (Set ℕ)} (hne : F.Nonempty)
    (all : ∀ R ∈ F, LimitsCompatible R w X L J P) :
    LimitsCompatible (⋃₀ F) w X L J P := by
  obtain ⟨R, hr⟩ := hne
  exact (all R hr).monoSpectrum (Set.subset_sUnion_of_mem hr)

/-- Intersections of compatible spectra retain precisely the infinitude
requirement. The empty intersection is also covered given a witness. -/
theorem LimitsCompatible.sInter_iff_infinite (h : LimitsCompatible S w X L J P)
    {F : Set (Set ℕ)} (all : ∀ R ∈ F, LimitsCompatible R w X L J P) :
    LimitsCompatible (⋂₀ F) w X L J P ↔ (⋂₀ F).Infinite := by
  rw [h.changeSpectrum]
  exact and_iff_left (Set.subset_sInter fun R hr => (all R hr).limitSizes_subset)

/-- One can omit any individual size absent from the limit space by
taking the complement of that singleton. -/
theorem LimitsCompatible.sInter_spectra (h : LimitsCompatible S w X L J P) :
    ⋂₀ {R | LimitsCompatible R w X L J P} = limitSizes X := by
  apply Set.Subset.antisymm
  · intro n hn
    by_contra absent
    have ok : LimitsCompatible (Set.univ \ {n}) w X L J P := by
      apply (h.changeSpectrum _).mpr
      refine ⟨Set.infinite_univ.sdiff (Set.finite_singleton _), ?_⟩
      exact fun i hi => ⟨Set.mem_univ _, fun eq => absent ((show i = n from eq) ▸ hi)⟩
    exact (Set.mem_sInter.mp hn _ ok).2 (Set.mem_singleton n)
  · exact Set.subset_sInter fun _ hr => limitSizes_subset hr

theorem LimitsCompatible.least_spectrum_iff (h : LimitsCompatible S w X L J P) (R : Set ℕ) :
    IsLeast {T | LimitsCompatible T w X L J P} R ↔ R = limitSizes X ∧ R.Infinite := by
  constructor
  · rintro ⟨ok, least⟩
    obtain ⟨inf, sub⟩ := (h.changeSpectrum R).mp ok
    refine ⟨Set.Subset.antisymm ?_ sub, inf⟩
    rw [← h.sInter_spectra]
    exact Set.subset_sInter fun _ hr => least hr
  · rintro ⟨rfl, inf⟩
    exact ⟨(h.changeSpectrum _).mpr ⟨inf, Set.Subset.rfl⟩, fun _ hr => limitSizes_subset hr⟩

theorem LimitsCompatible.exists_least_spectrum_iff (h : LimitsCompatible S w X L J P) :
    (∃ R, IsLeast {T | LimitsCompatible T w X L J P} R) ↔ (limitSizes X).Infinite := by
  constructor
  · rintro ⟨R, least⟩
    obtain ⟨rfl, inf⟩ := (h.least_spectrum_iff R).mp least
    exact inf
  · exact fun inf => ⟨limitSizes X, (h.least_spectrum_iff _).mpr ⟨rfl, inf⟩⟩

end InfiniteFamilies
