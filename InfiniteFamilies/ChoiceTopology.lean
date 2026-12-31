import InfiniteFamilies.BudgetChoices
import InfiniteFamilies.SpectralChoices

/-!
With fixed topological data, the choices of spectrum and budget factor.
Use characteristic functions for spectra and pointwise convergence for
budgets. The closure forgets precisely the two forms of growth at infinity.
-/

namespace InfiniteFamilies

open Filter Topology

variable {X : Set Branch} {L J P : Set (Set ℕ)} {S : Set ℕ} {w v : ℕ → ℕ}

/-- The feasible pairs for a fixed nonempty large-limit space. -/
def choiceSpace (X : Set Branch) (L J P : Set (Set ℕ)) : Set (Branch × (ℕ → ℕ)) :=
  {q | LimitsCompatible {i | q.1 i = true} q.2 X L J P}

/-- There is no further coupling between the spectrum and the budget. -/
theorem LimitsCompatible.changeChoices (h : LimitsCompatible S w X L J P)
    (hv : BudgetMatches (failureEdges (layerDown X)) v) (R : Set ℕ) (u : ℕ → ℕ) :
    LimitsCompatible R u X L J P ↔ R.Infinite ∧ limitSizes X ⊆ R ∧ Monotone u ∧ v ≤ u ∧
      (L.Nonempty → ¬ ∃ M, ∀ i, u i ≤ M) ∧ (J.Nonempty → ∃ r, 2 ≤ u r) := by
  constructor
  · intro hR
    have hi := ((h.changeSpectrum S).mp h).1
    have hu := (hR.changeSpectrum S).mpr ⟨hi, h.limitSizes_subset⟩
    exact ⟨((hR.changeSpectrum R).mp hR).1, hR.limitSizes_subset, (h.changeBudget hv u).mp hu⟩
  · rintro ⟨hi, sub, hw⟩
    exact (((h.changeBudget hv u).mpr hw).changeSpectrum R).mpr ⟨hi, sub⟩

/-- A point belongs to the closure exactly when it passes all finite
tests, even if the proposed spectrum is finite or growth stops too soon. -/
theorem LimitsCompatible.closure_choices (h : LimitsCompatible S w X L J P)
    (hv : BudgetMatches (failureEdges (layerDown X)) v) :
    closure (choiceSpace X L J P) =
      {q : Branch × (ℕ → ℕ) | limitSizes X ⊆ {i | q.1 i = true} ∧
        Monotone q.2 ∧ v ≤ q.2} := by
  apply Set.Subset.antisymm
  · have closed : IsClosed {q : Branch × (ℕ → ℕ) |
        limitSizes X ⊆ {i | q.1 i = true} ∧ Monotone q.2 ∧ v ≤ q.2} := by
      have one : IsClosed {q : Branch × (ℕ → ℕ) |
          ∀ i : limitSizes X, q.1 i = true} := by
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun i =>
          isClosed_eq ((continuous_apply (i : ℕ)).comp continuous_fst) continuous_const
      have two : IsClosed {q : Branch × (ℕ → ℕ) | Monotone q.2} :=
        isClosed_monotone.preimage continuous_snd
      have three : IsClosed {q : Branch × (ℕ → ℕ) | ∀ i, v i ≤ q.2 i} := by
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun i =>
          isClosed_le continuous_const ((continuous_apply i).comp continuous_snd)
      convert one.inter (two.inter three) using 1
      ext q
      exact ⟨fun t => ⟨fun i => t.1 i.2, t.2⟩, fun t => ⟨fun i hi => t.1 ⟨i, hi⟩, t.2⟩⟩
    apply closure_minimal _ closed
    intro q hq
    obtain ⟨_, sub, mon, le, _⟩ := (h.changeChoices hv _ _).mp hq
    exact ⟨sub, mon, le⟩
  · rintro ⟨a, u⟩ ⟨sub, mon, le⟩
    choose q valid fixed using h.extendBudget hv mon le
    let b : ℕ → Branch := fun n i => if i ≤ n then a i else true
    have left : Tendsto b atTop (𝓝 a) := tendsto_pi_nhds.mpr fun i =>
      tendsto_nhds_of_eventually_eq ((eventually_ge_atTop i).mono fun n hn => ite_eq_left hn)
    have right : Tendsto q atTop (𝓝 u) := tendsto_pi_nhds.mpr fun i =>
      tendsto_nhds_of_eventually_eq ((eventually_ge_atTop i).mono fun n hn => fixed n i hn)
    apply mem_closure_of_tendsto (left.prodMk_nhds right)
    apply Eventually.of_forall
    intro n
    apply ((valid n).changeSpectrum {i | b n i = true}).mpr
    constructor
    · intro fin
      obtain ⟨m, hm⟩ := fin.exists_le
      have := hm (m+n+1) (show b n (m+n+1) = true from ite_eq_right (by omega))
      omega
    · intro i hi
      change b n i = true
      exact ite_eq_right_iff.mpr fun _ => sub hi

/-- Closedness is equivalent to being able to take the least spectrum
and the pointwise least budget simultaneously. -/
theorem LimitsCompatible.isClosed_choices_iff (h : LimitsCompatible S w X L J P)
    (hv : BudgetMatches (failureEdges (layerDown X)) v) :
    IsClosed (choiceSpace X L J P) ↔ LimitsCompatible (limitSizes X) v X L J P := by
  have hvmon : Monotone v :=
    (hv.monotone_pos ((global_budget_iff _ _ _).mp h.2.2.2.1).2.1.univ).1
  constructor
  · intro closed
    let q := ((limitSizes X).boolIndicator, v)
    have eq : {i | q.1 i = true} = limitSizes X := Set.preimage_boolIndicator_true _
    have mem : q ∈ closure (choiceSpace X L J P) := by
      rw [h.closure_choices hv]
      exact ⟨eq.ge, hvmon, le_rfl⟩
    rw [closed.closure_eq] at mem
    change LimitsCompatible {i | q.1 i = true} v X L J P at mem
    rwa [eq] at mem
  · intro hleast
    obtain ⟨inf, _, _, _, unb, two⟩ := (h.changeChoices hv _ _).mp hleast
    apply isClosed_of_closure_subset
    rw [h.closure_choices hv]
    rintro q ⟨sub, mono, le⟩
    apply (h.changeChoices hv _ _).mpr
    refine ⟨inf.mono sub, sub, mono, le, ?_, ?_⟩
    · rintro hn ⟨m, hm⟩
      exact unb hn ⟨m, fun i => (le i).trans (hm i)⟩
    · intro hn
      obtain ⟨r, hr⟩ := two hn
      exact ⟨r, hr.trans (le r)⟩

theorem LimitsCompatible.isClosed_choices_iff_least (h : LimitsCompatible S w X L J P)
    (hv : BudgetMatches (failureEdges (layerDown X)) v) :
    IsClosed (choiceSpace X L J P) ↔
      (∃ R, IsLeast {T | LimitsCompatible T w X L J P} R) ∧
        ∃ u, IsLeast {q | LimitsCompatible S q X L J P} u := by
  rw [h.isClosed_choices_iff hv, h.exists_least_spectrum_iff, h.exists_least_budget_iff hv,
    h.changeChoices hv]
  have mon := (hv.monotone_pos ((global_budget_iff _ _ _).mp h.2.2.2.1).2.1.univ).1
  simp only [mon, le_refl, true_and]

end InfiniteFamilies
