import InfiniteFamilies.LargeLimits
import InfiniteFamilies.SelectiveLayer

/-!
Binary unions preserve prescribed spectra and the three extension operations
at the first limit. A maximal face of the union is maximal in whichever
summand contains it, but a maximal face of a summand can cease to be maximal.
-/

namespace InfiniteFamilies

variable {S : Set ℕ} {K H : Set (Set ℕ)}

theorem maximalPatterns_union_subset (K H : Set (Set ℕ)) :
    maximalPatterns (K ∪ H) ⊆ maximalPatterns K ∪ maximalPatterns H := by
  rintro b ⟨hk | hh, hmax⟩
  · exact Or.inl ⟨hk, fun t ht => hmax t (Or.inl ht)⟩
  · exact Or.inr ⟨hh, fun t ht => hmax t (Or.inr ht)⟩

/-- A common prescribed spectrum remains admissible after taking the union. -/
theorem TracePresentation.union (hk : TracePresentation S K) (hh : TracePresentation S H) :
    TracePresentation S (K ∪ H) := by
  obtain ⟨ek, fk, dk, ck, sk⟩ := (tracePresentation_iff _ _).mp hk
  obtain ⟨_, fh, dh, ch, sh⟩ := (tracePresentation_iff _ _).mp hh
  refine (tracePresentation_iff _ _).mpr ⟨Or.inl ek, ?_, ?_, ck.union ch, ?_⟩
  · rintro t (h | h)
    · exact fk t h
    · exact fh t h
  · rintro t (h | h) u sub
    · exact Or.inl (dk t h u sub)
    · exact Or.inr (dh t h u sub)
  · intro b hb
    have mem := closure_mono (maximalPatterns_union_subset K H) hb
    rw [closure_union] at mem
    exact mem.elim (sk b) (sh b)

theorem monotone_tailLinks : Monotone tailLinks := by
  intro _ _ sub _ h k
  obtain ⟨n, hn⟩ := h k
  exact ⟨n, fun t ht late => sub (hn t ht late)⟩

/-- Two failures of uniform extension can be witnessed on the same tail.
Taking the union of the two test sets defeats both families. -/
theorem tailLinks_union (hk : TracePresentation S K) (hh : TracePresentation S H) :
    tailLinks (K ∪ H) = tailLinks K ∪ tailLinks H := by
  have dk := ((tracePresentation_iff _ _).mp hk).2.2.1
  have dh := ((tracePresentation_iff _ _).mp hh).2.2.1
  apply Set.Subset.antisymm
  · intro A ha
    by_cases h : A ∈ tailLinks K
    · exact Or.inl h
    right
    obtain ⟨k, bad⟩ := not_forall.mp h
    intro r
    obtain ⟨n, hn⟩ := ha (r+k)
    refine ⟨n, fun t ht late => ?_⟩
    by_contra fail
    apply bad
    refine ⟨n, fun u hu far => ?_⟩
    have size := (Finset.card_union_le t u).trans (Nat.add_le_add ht hu)
    have all : ∀ i ∈ t ∪ u, n ≤ i := fun i hi =>
      (Finset.mem_union.mp hi).elim (late i) (far i)
    have mem := hn (t ∪ u) size all
    rw [Finset.coe_union] at mem
    rcases mem with mem | mem
    · exact dk _ mem _ (Set.union_subset_union_right _ Set.subset_union_right)
    · exact (fail (dh _ mem _ (Set.union_subset_union_right _ Set.subset_union_left))).elim
  · exact Set.union_subset (monotone_tailLinks Set.subset_union_left)
      (monotone_tailLinks Set.subset_union_right)

theorem appendDerivative_union (K H : Set (Set ℕ)) :
    appendDerivative (K ∪ H) = appendDerivative K ∪ appendDerivative H := by
  apply Set.Subset.antisymm
  · intro A ha
    by_cases h : A ∈ appendDerivative K
    · exact Or.inl h
    obtain ⟨n, bad⟩ := not_forall.mp h
    right
    intro m
    obtain ⟨i, hi, fresh, mem⟩ := ha (max n m)
    exact ⟨i, (le_max_right _ _).trans hi, fresh, mem.resolve_left fun h =>
      bad ⟨i, (le_max_left _ _).trans hi, fresh, h⟩⟩
  · exact Set.union_subset (monotone_appendDerivative Set.subset_union_left)
      (monotone_appendDerivative Set.subset_union_right)

theorem appendDerivative_iterate_union (K H : Set (Set ℕ)) (n : ℕ) :
    appendDerivative^[n] (K ∪ H) = appendDerivative^[n] K ∪ appendDerivative^[n] H := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, appendDerivative_union]

private theorem decreasing_union {α : Type} {P Q : ℕ → Set α} (hp : Antitone P)
    (hq : Antitone Q) : (⋂ n, P n ∪ Q n) = (⋂ n, P n) ∪ (⋂ n, Q n) := by
  ext x
  constructor
  · intro h
    by_cases hx : x ∈ ⋂ n, P n
    · exact Or.inl hx
    obtain ⟨n, hn⟩ := not_forall.mp (mt Set.mem_iInter.mpr hx)
    refine Or.inr (Set.mem_iInter.mpr fun m => ?_)
    exact hq (le_max_right n m)
      ((Set.mem_iInter.mp h (max n m)).resolve_left fun h' => hn (hp (le_max_left _ _) h'))
  · rintro (h | h)
    · exact Set.mem_iInter.mpr fun n => Or.inl (Set.mem_iInter.mp h n)
    · exact Set.mem_iInter.mpr fun n => Or.inr (Set.mem_iInter.mp h n)

private theorem append_antitone (hk : TracePresentation S K) :
    Antitone fun n : ℕ => appendDerivative^[n] K := by
  apply antitone_nat_of_succ_le
  intro n
  rw [Function.iterate_succ_apply]
  apply monotone_appendDerivative.iterate n
  intro A ha
  obtain ⟨i, _, _, hi⟩ := ha 0
  exact ((tracePresentation_iff _ _).mp hk).2.2.1 _ hi A (Set.subset_insert _ _)

theorem cbOmega_union (hk : TracePresentation S K) (hh : TracePresentation S H) :
    cbOmega (K ∪ H) = cbOmega K ∪ cbOmega H := by
  simp only [cbOmega, appendDerivative_iterate_union]
  exact decreasing_union (append_antitone hk) (append_antitone hh)

theorem strongOmega_union_of_presentation (hk : TracePresentation S K)
    (hh : TracePresentation S H) : strongOmega (K ∪ H) = strongOmega K ∪ strongOmega H :=
  strongOmega_union ((tracePresentation_iff _ _).mp hk).2.2.1
    ((tracePresentation_iff _ _).mp hh).2.2.1

private theorem large_antitone (K : Set (Set ℕ)) :
    Antitone fun n : ℕ => closure (largeMaximalPatterns K n) := by
  intro n m h
  exact closure_mono fun _ hb => ⟨hb.1, h.trans hb.2⟩

/-- Each limit of large maximal faces comes from at least one summand. -/
theorem largeLimits_union_subset (K H : Set (Set ℕ)) :
    largeLimits (K ∪ H) ⊆ largeLimits K ∪ largeLimits H := by
  unfold largeLimits
  rw [← decreasing_union (large_antitone K) (large_antitone H)]
  intro b hb
  refine Set.mem_iInter.mpr fun n => ?_
  rw [← closure_union]
  apply closure_mono _ (Set.mem_iInter.mp hb n)
  intro a ha
  rcases maximalPatterns_union_subset K H ha.1 with h | h
  · exact Or.inl ⟨h, ha.2⟩
  · exact Or.inr ⟨h, ha.2⟩

end InfiniteFamilies
