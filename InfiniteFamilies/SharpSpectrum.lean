import InfiniteFamilies.BoundedSpectrum
import InfiniteFamilies.SpectrumExtremes
import InfiniteFamilies.SpectrumMiddle
import InfiniteFamilies.SharpLower

/-!
Sharp bounds for changing the spectrum at a fixed cutoff and a prescribed
budget. A worst case does not depend on the proposed bound. It forces
the same lower bound even for extensions which may change the budget.
-/

namespace InfiniteFamilies
open scoped Classical

/-- A uniform bound on all new faces, with the original budget and the
four limit families preserved. The closed tail starts strictly above d. -/
def UniformSpectrumExtension (S : Set ℕ) (v : ℕ → ℕ) (d M : ℕ) : Prop :=
  ∀ K, TracePresentation Set.univ K → BudgetMatches (failureEdges K) v →
    (∀ b ∈ closure (largeMaximalPatterns K (d+1)), ({i | b i = true} : Set ℕ).ncard ∈ S) →
    ∃ H, K ⊆ H ∧ TracePresentation S H ∧ BudgetMatches (failureEdges H) v ∧
      largeLimits H = largeLimits K ∧ tailLinks H = tailLinks K ∧
      strongOmega H = strongOmega K ∧ cbOmega H = cbOmega K ∧
      ∀ t ∈ H, t ∉ K → t.ncard ≤ M

/-- When the budget passes d+1, small maximal supports have a finite
transversal. If it skips the entire interval [2,d+1], there are none. -/
noncomputable def spectrumExtensionLevel (S : Set ℕ) (v : ℕ → ℕ) (d : ℕ) : ℕ :=
  if ∃ r, d+1 < v r then
    if ∃ r, 2 ≤ v r ∧ v r ≤ d+1 then Nat.nth (· ∈ insert 0 S) d else 0
  else Nat.nth (· ∈ S) d

/-- A level no larger than d requires no new faces at all. -/
noncomputable def spectrumExtensionBound (S : Set ℕ) (v : ℕ → ℕ) (d : ℕ) : ℕ :=
  let n := spectrumExtensionLevel S v d
  if d < n then n else 0

variable {S : Set ℕ} {v : ℕ → ℕ} {d M : ℕ}

private theorem bound_iff :
    spectrumExtensionBound S v d ≤ M ↔ spectrumExtensionLevel S v d ≤ max d M := by
  simp only [spectrumExtensionBound]
  split <;> omega

/-- The optimal bound can be met without changing any entries on a
prescribed finite initial segment of labels. -/
theorem spectrumExtension_upper_prefix (hS : S.Infinite)
    (le : spectrumExtensionBound S v d ≤ M) :
  ∀ K, TracePresentation Set.univ K → BudgetMatches (failureEdges K) v →
    (∀ b ∈ closure (largeMaximalPatterns K (d+1)), ({i | b i = true} : Set ℕ).ncard ∈ S) →
    ∀ n : ℕ, ∃ H, K ⊆ H ∧ TracePresentation S H ∧ BudgetMatches (failureEdges H) v ∧
      largeLimits H = largeLimits K ∧ tailLinks H = tailLinks K ∧
      strongOmega H = strongOmega K ∧ cbOmega H = cbOmega K ∧
      (∀ t ∈ H, t ∉ K → t.ncard ≤ M) ∧
      ∀ t ∈ H, (∀ i ∈ t, i < n) → t ∈ K := by
  intro K hp cost tail
  rw [bound_iff,spectrumExtensionLevel] at le
  split at le
  next high =>
    split at le
    · exact exists_bounded_spectrum_extension_of_high_prefix hS hp cost le high tail
    next gap =>
      obtain ⟨empty,fin,down,cl,_⟩ := (tracePresentation_iff _ _).mp hp
      have pres : TracePresentation S K := (tracePresentation_iff _ _).mpr
        ⟨empty,fin,down,cl,fun b hb => tail b
          (closure_mono (no_small_maxima_of_gap hp cost high gap) hb)⟩
      intro n
      exact ⟨K,Set.Subset.rfl,pres,cost,rfl,rfl,rfl,rfl,
        fun _ ht no => (no ht).elim,fun _ ht _ => ht⟩
  next => exact exists_spectrum_extension_of_bound_prefix hS hp cost le tail

/-- For every old family of the given budget, the stated bound suffices. -/
theorem spectrumExtension_upper (hS : S.Infinite)
    (le : spectrumExtensionBound S v d ≤ M) : UniformSpectrumExtension S v d M := by
  intro K hp cost tail
  obtain ⟨H,sub,pres,cu,x,l,j,p,bd,_⟩ := spectrumExtension_upper_prefix hS le K hp cost tail 0
  exact ⟨H,sub,pres,cu,x,l,j,p,bd⟩

/-- One original family forces the bound against every extension using S.
The competitor need not preserve the budget or any of the limit families. -/
theorem exists_spectrum_extension_worst_case (hS : S.Infinite)
    (hv : Monotone v) (pos : ∀ i, 0 < v i) (d : ℕ) :
    ∃ K, TracePresentation Set.univ K ∧ BudgetMatches (failureEdges K) v ∧
      (∀ b ∈ closure (largeMaximalPatterns K (d+1)), ({i | b i = true} : Set ℕ).ncard ∈ S) ∧
      ∀ H, K ⊆ H → TracePresentation S H → ∀ M : ℕ,
        (∀ t ∈ H, t ∉ K → t.ncard ≤ M) → spectrumExtensionBound S v d ≤ M := by
  by_cases high : ∃ r, d+1 < v r
  · by_cases mid : ∃ r, 2 ≤ v r ∧ v r ≤ d+1
    · obtain ⟨K,hp,cost,tail,x,small,U,inf,level⟩ :=
        exists_middle_spectrum_example hS hv pos high mid
      refine ⟨K,hp,cost,tail,?_⟩
      intro H sub pres M bd
      rw [bound_iff,spectrumExtensionLevel,ite_eq_left high,ite_eq_left mid]
      obtain ⟨r,hr,le⟩ := mid
      have hd : 0 < d := by omega
      obtain ⟨a,ha,root,large⟩ := spectrum_bound_of_rooted_level (x := x) hS pres inf hd
        (fun t ht size => sub (level t ht size))
      by_cases old : a ∈ K
      · exact large.trans ((small _ old root).trans (le_max_left _ _))
      exact large.trans ((bd _ ha old).trans (le_max_right _ _))
    obtain ⟨K,pres,cost,_⟩ := exists_sharp_example hS hv pos
    have sizes := ((tracePresentation_iff _ _).mp pres).2.2.2.2
    refine ⟨K,pres.univ,cost,fun b hb => sizes b (closure_mono ?_ hb),?_⟩
    · exact fun _ h => h.1
    intro _ _ _ M _
    rw [bound_iff,spectrumExtensionLevel,ite_eq_left high,ite_eq_right mid]
    exact Nat.zero_le _
  have lo : ∀ r, v r ≤ d+1 := fun r => le_of_not_gt fun h => high ⟨r,h⟩
  obtain ⟨K,hp,cost,small,U,inf,level⟩ := exists_low_spectrum_example hv pos lo
  have none : largeMaximalPatterns K (d+1) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    exact fun _ h => (Nat.not_succ_le_self d) (h.2.trans (small _ h.1.1))
  refine ⟨K,hp,cost,by simp [none],?_⟩
  intro H sub pres M bd
  rw [bound_iff,spectrumExtensionLevel,ite_eq_right high]
  obtain ⟨a,ha,large⟩ := spectrum_bound_of_level (d := d) hS pres inf
    (fun t ht size => sub (level t ht size))
  by_cases old : a ∈ K
  · exact large.trans ((small _ old).trans (le_max_left _ _))
  exact large.trans ((bd _ ha old).trans (le_max_right _ _))

/-- The exact uniform bound when both the cutoff and the entire old
cost curve are fixed. In particular the bound is attained. -/
theorem uniformSpectrumExtension_iff (hS : S.Infinite)
    (hv : Monotone v) (pos : ∀ i, 0 < v i) :
    UniformSpectrumExtension S v d M ↔ spectrumExtensionBound S v d ≤ M := by
  refine ⟨fun lift => ?_,spectrumExtension_upper hS⟩
  obtain ⟨K,hp,cost,tail,worst⟩ := exists_spectrum_extension_worst_case hS hv pos d
  obtain ⟨H,sub,pres,_,_,_,_,_,bd⟩ := lift K hp cost tail
  exact worst H sub pres M bd

end InfiniteFamilies
