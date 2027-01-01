import InfiniteFamilies.LocalChoiceClosure

/-!
One sparse pool suffices to preserve both kinds of cofinite tests.
We leave late witnesses to all failures outside the pool, simultaneously
for all finite supports and all finite orders of the strong derivative.
-/

namespace InfiniteFamilies

/-- Place one witness to each of countably many cofinal requirements
in arbitrarily late gaps of a single increasing sequence. -/
private theorem witness_gaps {ι : Type*} [Countable ι] [Nonempty ι]
    (R : ι → Finset ℕ → Prop) :
    ∃ P : Set ℕ, P.Infinite ∧ ∀ i : ι,
      (∀ n : ℕ, ∃ t, R i t ∧ ∀ x ∈ t, n ≤ x) →
      ∀ n : ℕ, ∃ t, R i t ∧ ∀ x ∈ t, n ≤ x ∧ x ∉ P := by
  obtain ⟨e, onto⟩ := exists_surjective_nat ι
  have pick (i m : ℕ) : ∃ t : Finset ℕ, (∀ x ∈ t, m < x) ∧
      ((∀ n : ℕ, ∃ a, R (e i) a ∧ ∀ x ∈ a, n ≤ x) → R (e i) t) := by
    by_cases h : ∀ n : ℕ, ∃ a, R (e i) a ∧ ∀ x ∈ a, n ≤ x
    · obtain ⟨t, good, late⟩ := h (m+1)
      exact ⟨t, late, fun _ => good⟩
    exact ⟨∅, by simp, fun yes => (h yes).elim⟩
  choose t late good using pick
  let cut (m : ℕ) := max m ((Finset.range (m+1)).sup fun i => (t i m).sup id) + 1
  let b (j : ℕ) := cut^[j] 0
  have next (j) : b (j+1) = cut (b j) := Function.iterate_succ_apply' cut j 0
  have inc : StrictMono b := by
    apply strictMono_nat_of_lt_succ
    intro j
    rw [next]
    exact Nat.lt_succ_of_le (le_max_left _ _)
  refine ⟨Set.range b, Set.infinite_range_of_injective inc.injective, ?_⟩
  intro a
  obtain ⟨i, rfl⟩ := onto a
  intro freq n
  let j := max n i
  have nj := (le_max_left n i).trans (inc.id_le j)
  have ij := (le_max_right n i).trans (inc.id_le j)
  refine ⟨t i (b j), good _ _ freq, fun x hx => ?_⟩
  have lo := late _ _ x hx
  have hi : x < b (j+1) := by
    rw [next]
    have slot : i ∈ Finset.range (b j + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le ij)
    exact Nat.lt_succ_of_le (((Finset.le_sup (f := id) hx).trans
      (Finset.le_sup (f := fun l => (t l (b j)).sup id) slot)).trans (le_max_right _ _))
  refine ⟨nj.trans lo.le, ?_⟩
  rintro ⟨k, rfl⟩
  rcases le_or_gt k j with le | gt
  · exact lo.not_ge (inc.monotone le)
  exact hi.not_ge (inc.monotone gt)

variable {K H : Set (Set ℕ)} {P A : Set ℕ}

private def paddingFailure (K : Set (Set ℕ)) (q : Finset ℕ × ℕ × Bool) (t : Finset ℕ) : Prop :=
  if q.2.2 then t.card ≤ q.2.1 ∧ (q.1 : Set ℕ) ∪ (t : Set ℕ) ∉ K
  else ∃ x, t = {x} ∧ insert x (q.1 : Set ℕ) ∉ strongDerivative^[q.2.1] K

private def keepsFailures (K : Set (Set ℕ)) (P : Set ℕ) : Prop :=
  ∀ q, (∀ n : ℕ, ∃ t, paddingFailure K q t ∧ ∀ x ∈ t, n ≤ x) →
    ∀ n : ℕ, ∃ t, paddingFailure K q t ∧ ∀ x ∈ t, n ≤ x ∧ x ∉ P

private theorem tail_miss (keep : keepsFailures K P) (fin : A.Finite) (bad : A ∉ tailLinks K) :
    ∃ k, ∀ n : ℕ, ∃ t : Finset ℕ, t.card ≤ k ∧ A ∪ (t : Set ℕ) ∉ K ∧
      ∀ x ∈ t, n ≤ x ∧ x ∉ P := by
  obtain ⟨a, rfl⟩ := fin.exists_finset_coe
  simp only [tailLinks, Set.mem_ofPred] at bad
  push Not at bad
  obtain ⟨k, fail⟩ := bad
  have req := keep (a, k, true)
  simp only [paddingFailure, ↓reduceIte] at req
  have freq (n : ℕ) : ∃ t : Finset ℕ, (t.card ≤ k ∧ (a : Set ℕ) ∪ (t : Set ℕ) ∉ K) ∧
      ∀ x ∈ t, n ≤ x := by
    obtain ⟨t, size, late, miss⟩ := fail n
    exact ⟨t, ⟨size, miss⟩, late⟩
  refine ⟨k, fun n => ?_⟩
  obtain ⟨t, ⟨size, miss⟩, late⟩ := req freq n
  exact ⟨t, size, miss, late⟩

private theorem strong_miss (keep : keepsFailures K P) (fin : A.Finite) {k : ℕ}
    (bad : A ∉ strongDerivative (strongDerivative^[k] K)) (n : ℕ) :
    ∃ i ≥ n, i ∉ P ∧ insert i A ∉ strongDerivative^[k] K := by
  obtain ⟨a, rfl⟩ := fin.exists_finset_coe
  have inf : {i : ℕ | insert i (a : Set ℕ) ∉ strongDerivative^[k] K}.Infinite :=
    fun h => bad ((mem_strongDerivative_iff_finite_exceptions a.finite_toSet).mpr h)
  have req := keep (a, k, false)
  simp only [paddingFailure, Bool.false_eq_true, ↓reduceIte] at req
  have freq (m : ℕ) : ∃ t : Finset ℕ,
      (∃ x, t = {x} ∧ insert x (a : Set ℕ) ∉ strongDerivative^[k] K) ∧
      ∀ x ∈ t, m ≤ x := by
    obtain ⟨x, miss, gt⟩ := inf.exists_gt m
    exact ⟨{x}, ⟨x, rfl, miss⟩, by simpa using gt.le⟩
  obtain ⟨_, ⟨x, rfl, miss⟩, late⟩ := req freq n
  have pair := late x (Finset.mem_singleton_self _)
  exact ⟨x, pair.1, pair.2, miss⟩

private theorem large_from_strong (fin : A.Finite) {k : ℕ}
    (h : A ∈ strongDerivative^[k] H) :
    ∃ t ∈ H, A ⊆ t ∧ A.ncard + k ≤ t.ncard := by
  induction k generalizing A with
  | zero => exact ⟨A, h, Set.Subset.rfl, by simp⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at h
    obtain ⟨n, hn⟩ := h
    obtain ⟨fresh, face⟩ := hn n le_rfl
    obtain ⟨t, ht, sub, size⟩ := ih (fin.insert n) face
    rw [Set.ncard_insert_of_notMem fresh fin] at size
    exact ⟨t, ht, (Set.subset_insert _ _).trans sub, by omega⟩

private theorem strong_transfer (hp : TracePresentation Set.univ K)
    (keep : keepsFailures K P) {n M : ℕ}
    (protect : ∀ t ∈ H, M ≤ t.ncard → ∃ s ∈ K, ∀ i ∈ t, (i < n ∨ i ∉ P) → i ∈ s)
    (fin : A.Finite) (safe : ∀ i ∈ A, i < n ∨ i ∉ P) (k : ℕ)
    (h : A ∈ strongDerivative^[M + k] H) : A ∈ strongDerivative^[k] K := by
  induction k generalizing A with
  | zero =>
    obtain ⟨t, ht, sub, size⟩ := large_from_strong fin h
    obtain ⟨s, hs, inc⟩ := protect t ht (by omega)
    exact ((tracePresentation_iff _ _).mp hp).2.2.1 _ hs A (fun i hi => inc i (sub hi) (safe i hi))
  | succ k ih =>
    rw [Nat.add_succ, Function.iterate_succ_apply'] at h
    rw [Function.iterate_succ_apply']
    obtain ⟨d, hd⟩ := h
    by_contra bad
    obtain ⟨i, late, free, miss⟩ := strong_miss keep fin bad d
    apply miss
    refine ih (fin.insert i) ?_ (hd i late).2
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | old
    · exact Or.inr free
    exact safe x old

private theorem tail_transfer (hp : TracePresentation Set.univ K)
    (hh : TracePresentation Set.univ H) (keep : keepsFailures K P) {n M : ℕ}
    (protect : ∀ t ∈ H, M ≤ t.ncard → ∃ s ∈ K, ∀ i ∈ t, (i < n ∨ i ∉ P) → i ∈ s)
    (fin : A.Finite) (early : ∀ i ∈ A, i < n) (ha : A ∈ tailLinks H) :
    A ∈ tailLinks K := by
  by_contra bad
  obtain ⟨k, fail⟩ := tail_miss keep fin bad
  obtain ⟨d, cover⟩ := ha (k+M)
  obtain ⟨t, size, miss, late⟩ := fail d
  obtain ⟨u, hu, card⟩ :=
    (Set.infinite_univ.sdiff (Set.finite_Iio d)).exists_subset_card_eq M
  have face := cover (t ∪ u) ((Finset.card_union_le _ _).trans (Nat.add_le_add size card.le))
    (fun i hi => (Finset.mem_union.mp hi).elim (fun h => (late i h).1)
      (fun h => le_of_not_gt (hu h).2))
  have sub : (u : Set ℕ) ⊆ A ∪ ((t ∪ u : Finset ℕ) : Set ℕ) :=
    fun _ h => Or.inr (Finset.mem_union_right _ h)
  have large := Set.ncard_le_ncard sub (((tracePresentation_iff _ _).mp hh).2.1 _ face)
  rw [Set.ncard_coe_finset, card] at large
  obtain ⟨s, hs, inc⟩ := protect _ face large
  apply miss
  refine ((tracePresentation_iff _ _).mp hp).2.2.1 _ hs _ ?_
  intro i hi
  rcases hi with h | h
  · exact inc i (Or.inl h) (Or.inl (early i h))
  exact inc i (Or.inr (Finset.mem_union_left _ h)) (Or.inr (late i h).2)

/-- A single infinite padding pool protects all finite-order strong
failures and all uniform tail failures. The size cutoff in the transfer
hypothesis may depend on the observed prefix. -/
theorem exists_strong_padding_pool (hp : TracePresentation Set.univ K) :
    ∃ P : Set ℕ, P.Infinite ∧ ∀ H : Set (Set ℕ), TracePresentation Set.univ H →
      (∀ n : ℕ, ∃ M : ℕ, ∀ t ∈ H, M ≤ t.ncard →
        ∃ s ∈ K, ∀ i ∈ t, (i < n ∨ i ∉ P) → i ∈ s) →
      tailLinks H ⊆ tailLinks K ∧ strongOmega H ⊆ strongOmega K := by
  obtain ⟨P, inf, keep⟩ := witness_gaps (paddingFailure K)
  refine ⟨P, inf, fun H hh protect => ⟨?_, ?_⟩⟩
  · intro A ha
    have fin := ((tracePresentation_iff _ _).mp hh).2.1 _ (tailLinks_subset H ha)
    obtain ⟨d, bound⟩ := fin.exists_le
    obtain ⟨M, step⟩ := protect (d+1)
    exact tail_transfer hp hh keep step fin (fun i hi => Nat.lt_succ_of_le (bound i hi)) ha
  · intro A ha
    have fin := ((tracePresentation_iff _ _).mp hh).2.1 _ (strongOmega_subset H ha)
    obtain ⟨d, bound⟩ := fin.exists_le
    obtain ⟨M, step⟩ := protect (d+1)
    exact Set.mem_iInter.mpr fun k => strong_transfer hp keep step fin
      (fun i hi => Or.inl (Nat.lt_succ_of_le (bound i hi))) k (Set.mem_iInter.mp ha (M+k))

end InfiniteFamilies
