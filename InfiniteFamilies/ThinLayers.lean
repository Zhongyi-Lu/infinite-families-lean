import InfiniteFamilies.SelectiveLayer

/-!
An enlargement can preserve the first limit of strong derivatives or
the entire tail-extension family. New faces must have arbitrarily late
forbidden extensions of size one or of uniformly bounded size, respectively.
-/

namespace InfiniteFamilies

variable {S : Set ℕ} {H K : Set (Set ℕ)} {P : Set ℕ}
  {p q : ℕ → ℕ} {Y : ℕ → Set Branch}

/-- A one-step inclusion squeezes the two strong derivative sequences
between consecutive levels of each other. -/
theorem strongOmega_eq_of_step (sub : H ⊆ K) (step : strongDerivative K ⊆ H) :
    strongOmega K = strongOmega H := by
  apply Set.Subset.antisymm
  · intro A h
    refine Set.mem_iInter.mpr fun k => (monotone_strongDerivative.iterate k) step ?_
    rw [← Function.iterate_succ_apply]
    exact Set.mem_iInter.mp h (k + 1)
  · exact fun _ h => Set.mem_iInter.mpr fun k =>
      (monotone_strongDerivative.iterate k) sub (Set.mem_iInter.mp h k)

/-- If each new face lacks arbitrarily late singleton extensions, none
survives even the first strong step. -/
theorem strongOmega_eq_of_cofinal_miss (hk : TracePresentation S K) (sub : H ⊆ K)
    (miss : ∀ A ∈ K, A ∉ H → ∀ i : ℕ, ∃ j ≥ i, insert j A ∉ K) :
    strongOmega K = strongOmega H := by
  have down := ((tracePresentation_iff _ _).mp hk).2.2.1
  apply strongOmega_eq_of_step sub
  rintro A ⟨n, hn⟩
  by_contra bad
  have mem := down _ (hn n le_rfl).2 _ (Set.subset_insert n A)
  obtain ⟨j, hj, fail⟩ := miss A mem bad n
  exact fail (hn j hj).2

/-- Reserve k extra places beyond the requested size. If an extension
left the original family, one more bounded test would defeat the enlarged
family on the very same tail. -/
theorem tailLinks_eq_of_bounded_miss (sub : H ⊆ K) {k : ℕ}
    (miss : ∀ A ∈ K, A ∉ H → ∀ n : ℕ, ∃ t : Finset ℕ, t.card ≤ k ∧
      (∀ i ∈ t, n ≤ i) ∧ A ∪ (t : Set ℕ) ∉ K) :
    tailLinks K = tailLinks H := by
  apply Set.Subset.antisymm
  · intro A h r
    obtain ⟨n, hn⟩ := h (r + k)
    refine ⟨n, fun s hs late => ?_⟩
    by_contra bad
    obtain ⟨t, ht, far, fail⟩ := miss _ (hn s (hs.trans (Nat.le_add_right _ _)) late) bad n
    apply fail
    rw [Set.union_assoc, ← Finset.coe_union]
    exact hn (s ∪ t) ((Finset.card_union_le _ _).trans (Nat.add_le_add hs ht))
      (fun i hi => (Finset.mem_union.mp hi).elim (late i) (far i))
  · intro A h k
    obtain ⟨n, hn⟩ := h k
    exact ⟨n, fun t ht late => sub (hn t ht late)⟩

/-- A common pool with infinite complement isolates all new faces from
the first strong step. The cutoff may depend on the face. -/
theorem strongOmega_eq_of_pool (hk : TracePresentation S K) (sub : H ⊆ K)
    (hP : Pᶜ.Infinite)
    (pool : ∀ A ∈ K, A ∉ H → ∃ d : ℕ, ∀ i ≥ d, insert i A ∈ K → i ∈ P) :
    strongOmega K = strongOmega H := by
  apply strongOmega_eq_of_cofinal_miss hk sub
  intro A ha bad n
  obtain ⟨d, hd⟩ := pool A ha bad
  obtain ⟨i, outside, hi⟩ := hP.exists_gt (max n d)
  exact ⟨i, (le_max_left _ _).trans hi.le,
    fun h => outside (hd i ((le_max_right _ _).trans hi.le) h)⟩

/-- Cofinal pairs of blocked labels suffice. The pairs need not be
disjoint as long as both coordinates eventually escape every prefix. -/
theorem tailLinks_eq_of_pair (sub : H ⊆ K) (late : ∀ i, i ≤ p i ∧ i ≤ q i)
    (pair : ∀ A ∈ K, A ∉ H → ∃ d : ℕ, ∀ i ≥ d, insert (p i) (insert (q i) A) ∉ K) :
    tailLinks K = tailLinks H := by
  apply tailLinks_eq_of_bounded_miss sub (k := 2)
  intro A ha bad n
  obtain ⟨d, hd⟩ := pair A ha bad
  let r := max n d
  have nr : n ≤ r := le_max_left _ _
  refine ⟨{p r, q r}, (Finset.card_insert_le _ _).trans (by simp), ?_, ?_⟩
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact nr.trans (late r).1
    · exact nr.trans (late r).2
  · rw [Finset.coe_insert, Finset.coe_singleton, Set.union_insert, Set.union_singleton]
    exact hd r (le_max_right _ _)

/-- Any layer generating a superset of A has index at most an upper
bound of A, since the prefix of every later layer is an old face. -/
private theorem early_generator (hp : TracePresentation S H)
    (gen : ∀ A ∈ K, A ∉ H → ∃ n, A ∈ layerDown (Y n))
    (early : ∀ n, ∀ b ∈ Y n, {i | i < n ∧ b i = true} ∈ H)
    {A C : Set ℕ} (bad : A ∉ H) {d : ℕ} (bound : ∀ i ∈ A, i ≤ d)
    (hc : C ∈ K) (sub : A ⊆ C) : ∃ n ≤ d, C ∈ layerDown (Y n) := by
  have down := ((tracePresentation_iff _ _).mp hp).2.2.1
  obtain ⟨n, b, hb, inc⟩ := gen C hc (fun h => bad (down _ h _ sub))
  refine ⟨n, ?_, b, hb, inc⟩
  exact le_of_not_gt fun gt => bad (down _ (early n b hb) _
    (fun i hi => ⟨(bound i hi).trans_lt gt, inc (sub hi)⟩))

/-- When all positive labels after the prefix belong to the pool, every
new face eventually has only extensions from the same pool. -/
theorem strongOmega_eq_of_pool_layers (hp : TracePresentation S H) (hk : TracePresentation S K)
    (sub : H ⊆ K) (gen : ∀ A ∈ K, A ∉ H → ∃ n, A ∈ layerDown (Y n))
    (early : ∀ n, ∀ b ∈ Y n, {i | i < n ∧ b i = true} ∈ H)
    (hP : Pᶜ.Infinite) (pool : ∀ n, ∀ b ∈ Y n, ∀ i ≥ n, b i = true → i ∈ P) :
    strongOmega K = strongOmega H := by
  apply strongOmega_eq_of_pool hk sub hP
  intro A ha bad
  obtain ⟨d, bound⟩ := (((tracePresentation_iff _ _).mp hk).2.1 _ ha).exists_le
  refine ⟨d, fun i hi mem => ?_⟩
  obtain ⟨n, hn, b, hb, inc⟩ := early_generator hp gen early bad bound mem (Set.subset_insert _ _)
  exact pool n b hb i (hn.trans hi) (inc (Set.mem_insert i A))

/-- A common sequence of forbidden pairs beyond the prefix prevents the
new layers from enlarging the uniform tail-extension family. -/
theorem tailLinks_eq_of_pair_layers (hp : TracePresentation S H) (hk : TracePresentation S K)
    (sub : H ⊆ K) (gen : ∀ A ∈ K, A ∉ H → ∃ n, A ∈ layerDown (Y n))
    (early : ∀ n, ∀ b ∈ Y n, {i | i < n ∧ b i = true} ∈ H)
    (late : ∀ i, i ≤ p i ∧ i ≤ q i)
    (pair : ∀ n, ∀ b ∈ Y n, ∀ i ≥ n, ¬ (b (p i) = true ∧ b (q i) = true)) :
    tailLinks K = tailLinks H := by
  apply tailLinks_eq_of_pair sub late
  intro A ha bad
  obtain ⟨d, bound⟩ := (((tracePresentation_iff _ _).mp hk).2.1 _ ha).exists_le
  refine ⟨d, fun i hi mem => ?_⟩
  obtain ⟨n, hn, b, hb, inc⟩ := early_generator hp gen early bad bound mem
    ((Set.subset_insert _ _).trans (Set.subset_insert _ _))
  exact pair n b hb i (hn.trans hi)
    ⟨inc (Set.mem_insert _ _), inc (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩

end InfiniteFamilies
