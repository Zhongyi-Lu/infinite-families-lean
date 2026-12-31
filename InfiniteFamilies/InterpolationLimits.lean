import InfiniteFamilies.DerivativeUnion

/-!
A uniform bound on newly added faces suffices to preserve all four
topological targets of interpolation. No bound on their number is needed.
-/

namespace InfiniteFamilies

variable {K L : Set (Set ℕ)} {M : ℕ}

/-- A fixed finite shift does not affect the intersection of all iterates. -/
private theorem limit_eq_of_shift {T : Set (Set ℕ) → Set (Set ℕ)}
    (mono : Monotone T) (sub : K ⊆ L) (step : T^[M] L ⊆ K) :
    (⋂ n : ℕ, T^[n] L) = ⋂ n : ℕ, T^[n] K := by
  apply Set.Subset.antisymm
  · intro A h
    refine Set.mem_iInter.mpr fun n => (mono.iterate n) step ?_
    have mem := Set.mem_iInter.mp h (n + M)
    rwa [Function.iterate_add_apply] at mem
  · exact fun _ h => Set.mem_iInter.mpr fun n => (mono.iterate n) sub (Set.mem_iInter.mp h n)

/-- Above the cutoff the maximal patterns agree, since an extension of
a large face is itself large. Only these cutoffs enter the limiting set. -/
private theorem largeLimits_of_bound (fin : ∀ a ∈ L, a.Finite) (sub : K ⊆ L)
    (bd : ∀ a ∈ L, a ∉ K → a.ncard ≤ M) : largeLimits L = largeLimits K := by
  have old (a : Set ℕ) (ha : a ∈ L) (big : M < a.ncard) : a ∈ K := by
    by_contra bad
    exact big.not_ge (bd a ha bad)
  apply Set.Subset.antisymm
  · intro b hb
    refine Set.mem_iInter.mpr fun n => closure_mono ?_
      (Set.mem_iInter.mp hb (max n (M+1)))
    rintro c ⟨⟨hc, hmax⟩, big⟩
    obtain ⟨hn, hm⟩ := max_le_iff.mp big
    exact ⟨⟨old _ hc hm, fun t ht => hmax t (sub ht)⟩, hn⟩
  · intro b hb
    refine Set.mem_iInter.mpr fun n => closure_mono ?_
      (Set.mem_iInter.mp hb (max n (M+1)))
    rintro c ⟨⟨hc, hmax⟩, big⟩
    obtain ⟨hn, hm⟩ := max_le_iff.mp big
    exact ⟨⟨sub hc, fun t ht inc =>
      hmax t (old t ht (hm.trans (Set.ncard_le_ncard inc (fin t ht)))) inc⟩, hn⟩

/-- Adding faces of uniformly bounded cardinality preserves the tail links,
both first-limit derivatives and the limits of large maximal members. -/
theorem bounded_extension_limits {S : Set ℕ}
    (hp : TracePresentation S K) (hl : TracePresentation S L) (sub : K ⊆ L)
    (bd : ∀ a ∈ L, a ∉ K → a.ncard ≤ M) :
    tailLinks L = tailLinks K ∧ strongOmega L = strongOmega K ∧ cbOmega L = cbOmega K ∧
      largeLimits L = largeLimits K := by
  obtain ⟨_, fin, down, _, _⟩ := (tracePresentation_iff _ _).mp hl
  have dk := ((tracePresentation_iff _ _).mp hp).2.2.1
  -- Each fresh extension spends one unit of the remaining size bound.
  have size (n : ℕ) (A : Set ℕ) (ha : A ∈ appendDerivative^[n] L) (bad : A ∉ K) :
      A.ncard + n ≤ M := by
    induction n generalizing A with
    | zero => exact bd A ha bad
    | succ n ih =>
      have hf := fin A (appendDerivative_iterate_antitone down (Nat.zero_le (n+1)) ha)
      rw [Function.iterate_succ_apply'] at ha
      obtain ⟨i, _, fresh, ext⟩ := ha 0
      have rem := ih _ ext (fun h => bad (dk _ h _ (Set.subset_insert _ _)))
      rw [Set.ncard_insert_of_notMem fresh hf] at rem
      omega
  have step : appendDerivative^[M+1] L ⊆ K := by
    intro A ha
    by_contra bad
    have := size _ _ ha bad
    omega
  have strong := (strongDerivative_iterate_subset L (M+1)).trans step
  refine ⟨Set.Subset.antisymm ?_ (monotone_tailLinks sub),
    limit_eq_of_shift monotone_strongDerivative sub strong,
    limit_eq_of_shift monotone_appendDerivative sub step, largeLimits_of_bound fin sub bd⟩
  -- Use the same shift in the size of a uniform tail test.
  intro A h k
  obtain ⟨n, hn⟩ := h (k + (M+1))
  refine ⟨n, fun t ht late => strong ?_⟩
  have hf := fin _ (hn t (ht.trans (Nat.le_add_right _ _)) late)
  refine mem_strongDerivative_of_tail hf ⟨n, fun u hu far => ?_⟩
  have mem := hn (t ∪ u) ((Finset.card_union_le _ _).trans (Nat.add_le_add ht hu))
    (fun i hi => (Finset.mem_union.mp hi).elim (late i) (far i))
  rwa [Finset.coe_union, ← Set.union_assoc] at mem

end InfiniteFamilies
