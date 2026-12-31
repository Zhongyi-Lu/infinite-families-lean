import InfiniteFamilies.SelectiveLayer

/-!
Adding terminal faces. When each new support has only finitely many
one-point extensions, one ordinary derivative removes all new supports.
A one-step shift has no effect at the first limit. Uniform tail tests
absorb the same shift by allowing one extra label in a test.
-/

namespace InfiniteFamilies

variable {S : Set ℕ} {H K : Set (Set ℕ)}

/-- Monotone iteration at the first limit is insensitive to a one-step
sandwich. No closedness or heredity is used here. -/
private theorem limit_eq_of_step {T : Set (Set ℕ) → Set (Set ℕ)}
    (mono : Monotone T) (sub : H ⊆ K) (step : T K ⊆ H) :
    (⋂ n : ℕ, T^[n] K) = ⋂ n : ℕ, T^[n] H := by
  apply Set.Subset.antisymm
  · intro A h
    refine Set.mem_iInter.mpr fun n => (mono.iterate n) step ?_
    have mem := Set.mem_iInter.mp h (n+1)
    rwa [Function.iterate_succ_apply] at mem
  · exact fun _ h => Set.mem_iInter.mpr fun n => (mono.iterate n) sub (Set.mem_iInter.mp h n)

/-- A finite number of one-point extensions outside H rules out every
new support from the first ordinary derivative. -/
theorem appendDerivative_subset_of_finite_extensions (hk : TracePresentation S K)
    (hf : ∀ A ∈ K \ H, {i : ℕ | insert i A ∈ K}.Finite) :
    appendDerivative K ⊆ H := by
  intro A h
  obtain ⟨i, _, _, face⟩ := h 0
  have down := ((tracePresentation_iff _ _).mp hk).2.2.1
  have mem : A ∈ K := down _ face _ (Set.subset_insert i A)
  by_contra bad
  obtain ⟨m, hm⟩ := (hf _ ⟨mem, bad⟩).exists_le
  obtain ⟨j, hj, _, ext⟩ := h (m+1)
  exact (hm j ext).not_gt hj

/-- At finite size k, use the tail bound at size k+1 and append one
fresh late label. Thus every size-k extension lies in the first derivative. -/
theorem tailLinks_eq_of_appendDerivative_subset (hk : TracePresentation S K)
    (sub : H ⊆ K) (step : appendDerivative K ⊆ H) : tailLinks K = tailLinks H := by
  have fin := ((tracePresentation_iff _ _).mp hk).2.1
  apply Set.Subset.antisymm
  · intro A h k
    obtain ⟨n, hn⟩ := h (k+1)
    refine ⟨n, fun t ht late => step ?_⟩
    obtain ⟨m, hm⟩ := (fin _ (hn t (Nat.le_succ_of_le ht) late)).exists_le
    intro d
    let i := max n (max d (m+1))
    have hi : n ≤ i ∧ d ≤ i ∧ m < i := by unfold i; omega
    refine ⟨i, hi.2.1, fun h => (hm i h).not_gt hi.2.2, ?_⟩
    have ext := hn (insert i t) ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ht))
      (fun j hj => (Finset.mem_insert.mp hj).elim (fun eq => eq.symm ▸ hi.1) (late j))
    rwa [Finset.coe_insert, Set.union_insert] at ext
  · intro A h k
    obtain ⟨n, hn⟩ := h k
    exact ⟨n, fun t ht late => sub (hn t ht late)⟩

/-- A family may gain arbitrarily large terminal faces while all three
first-limit families stay fixed. -/
theorem derivatives_eq_of_finite_extensions (hk : TracePresentation S K)
    (sub : H ⊆ K) (hf : ∀ A ∈ K \ H, {i : ℕ | insert i A ∈ K}.Finite) :
    tailLinks K = tailLinks H ∧ strongOmega K = strongOmega H ∧ cbOmega K = cbOmega H := by
  have step := appendDerivative_subset_of_finite_extensions hk hf
  have strong : strongDerivative K ⊆ appendDerivative K := strongDerivative_iterate_subset K 1
  exact ⟨tailLinks_eq_of_appendDerivative_subset hk sub step,
    limit_eq_of_step monotone_strongDerivative sub (strong.trans step),
    limit_eq_of_step monotone_appendDerivative sub step⟩

/-- A support outside H cannot appear in blocks past its own largest
coordinate. The finitely many earlier blocks have finite union. -/
theorem finite_extensions_of_spikes (hh : TracePresentation S H) (B : ℕ → Finset ℕ)
    (eq : K = H ∪ {s | ∃ n, s ⊆ (B n : Set ℕ)})
    (hprefix : ∀ n, (B n : Set ℕ) ∩ Set.Iio n ∈ H) :
    ∀ A ∈ K \ H, {i : ℕ | insert i A ∈ K}.Finite := by
  have down := ((tracePresentation_iff _ _).mp hh).2.2.1
  subst K
  rintro A ⟨mem, bad⟩
  obtain ⟨k, sub⟩ := mem.resolve_left bad
  obtain ⟨m, hm⟩ := ((B k).finite_toSet.subset sub).exists_le
  apply ((Set.finite_Iic m).biUnion (t := fun j => (B j : Set ℕ))
    (fun j _ => (B j).finite_toSet)).subset
  intro i hi
  rcases hi with face | ⟨j, ext⟩
  · exact (bad (down _ face _ (Set.subset_insert i A))).elim
  have le : j ≤ m := by
    by_contra! gt
    exact bad (down _ (hprefix j) _ (fun x hx =>
      ⟨ext (Set.mem_insert_of_mem _ hx), (hm x hx).trans_lt gt⟩))
  exact Set.mem_iUnion₂.mpr ⟨j, le, ext (Set.mem_insert _ _)⟩

theorem derivatives_eq_of_spikes (hh : TracePresentation S H) (hk : TracePresentation S K)
    (B : ℕ → Finset ℕ) (eq : K = H ∪ {s | ∃ n, s ⊆ (B n : Set ℕ)})
    (hprefix : ∀ n, (B n : Set ℕ) ∩ Set.Iio n ∈ H) :
    tailLinks K = tailLinks H ∧ strongOmega K = strongOmega H ∧ cbOmega K = cbOmega H :=
  derivatives_eq_of_finite_extensions hk (by rw [eq]; exact Set.subset_union_left)
    (finite_extensions_of_spikes hh B eq hprefix)

end InfiniteFamilies
