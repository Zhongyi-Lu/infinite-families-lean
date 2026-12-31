import InfiniteFamilies.TailBudgetBasic

/-!
Finite representative families for bounded deletion queries. Branching
on the points of a chosen witness works even if the input family is
infinite and there is no common bound on its member sizes.
-/

namespace InfiniteFamilies

/-- If some P-set avoids a deletion of size at most r, one in the same
fixed finite window does. The window is chosen before the deletion. -/
theorem exists_representative_window (P : Finset ℕ → Prop) (r : ℕ) :
    ∃ d : ℕ, ∀ D : Finset ℕ, D.card ≤ r → (∃ t, P t ∧ Disjoint t D) →
      ∃ t, P t ∧ (∀ i ∈ t, i < d) ∧ Disjoint t D := by
  induction r generalizing P with
  | zero =>
    by_cases h : ∃ t, P t
    · obtain ⟨t, ht⟩ := h
      obtain ⟨m, hm⟩ := t.finite_toSet.exists_le
      refine ⟨m+1, fun D hd _ => ⟨t, ht, fun i hi => Nat.lt_succ_of_le (hm i hi), ?_⟩⟩
      rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hd)]
      exact disjoint_bot_right
    · exact ⟨0, fun _ _ ⟨t, ht, _⟩ => (h ⟨t, ht⟩).elim⟩
  | succ r ih =>
    by_cases h : ∃ t, P t
    · obtain ⟨t, ht⟩ := h
      obtain ⟨m, hm⟩ := t.finite_toSet.exists_le
      choose d bound using fun i : ℕ => ih (fun u => P u ∧ i ∉ u)
      refine ⟨max (m+1) (t.sup d), fun D hd hex => ?_⟩
      by_cases hdis : Disjoint t D
      · exact ⟨t, ht, fun i hi => (Nat.lt_succ_of_le (hm i hi)).trans_le
          (le_max_left _ _), hdis⟩
      obtain ⟨i, hit, hiD⟩ := Finset.not_disjoint_iff.mp hdis
      have he : (D.erase i).card ≤ r := by
        rw [Finset.card_erase_of_mem hiD]
        omega
      obtain ⟨u, hu, dis⟩ := hex
      have havoid : i ∉ u := fun hi => Finset.disjoint_left.mp dis hi hiD
      obtain ⟨v, ⟨hv, hi⟩, near, dis'⟩ := bound i (D.erase i) he
        ⟨u, ⟨hu, havoid⟩, dis.mono_right (Finset.erase_subset _ _)⟩
      refine ⟨v, hv, fun j hj => (near j hj).trans_le
        ((Finset.le_sup (f := d) hit).trans (le_max_right _ _)), Finset.disjoint_left.mpr ?_⟩
      intro j hj hjD
      exact Finset.disjoint_left.mp dis' hj
        (Finset.mem_erase.mpr ⟨fun hji => hi (hji ▸ hj), hjD⟩)
    · exact ⟨0, fun _ _ ⟨t, ht, _⟩ => (h ⟨t, ht⟩).elim⟩

variable {L : Set (Set ℕ)} {v w : ℕ → ℕ}

/-- Every deletion of size at most r leaves an exact-sized nonface in
one finite window, provided w dominates the local budget. -/
theorem exists_window_witness (hp : TracePresentation Set.univ L)
    (hv : BudgetMatches (failureEdges L) v) (hle : v ≤ w) (r : ℕ) :
    ∃ d : ℕ, ∀ D : Finset ℕ, D.card ≤ r →
      ∃ t : Finset ℕ, t.card = w r ∧ (∀ i ∈ t, i < d) ∧
        (t : Set ℕ) ∉ L ∧ Disjoint t D := by
  obtain ⟨d, hd⟩ := exists_representative_window
    (fun t => t.card = w r ∧ (t : Set ℕ) ∉ L) r
  refine ⟨d, fun D hD => ?_⟩
  have ex : ∃ t : Finset ℕ, (t.card = w r ∧ (t : Set ℕ) ∉ L) ∧ Disjoint t D := by
    obtain ⟨t, ht, bad, dis⟩ := (budgetMatches_le_iff_avoid hp hv w).mp hle r D hD
    obtain ⟨u, hu, hcard⟩ :=
      (Set.infinite_univ.sdiff (t ∪ D).finite_toSet).exists_subset_card_eq (w r - t.card)
    have clean : Disjoint t u :=
      Finset.disjoint_left.mpr fun _ hi hi' => (hu hi').2 (Finset.mem_union_left _ hi)
    refine ⟨t ∪ u, ⟨?_, fun h => bad (((tracePresentation_iff _ _).mp hp).2.2.1 _ h _
      (fun _ hi => Finset.mem_union_left _ hi))⟩, Finset.disjoint_left.mpr ?_⟩
    · rw [Finset.card_union_of_disjoint clean, hcard, Nat.add_sub_of_le ht]
    · intro i hi hiD
      rcases Finset.mem_union.mp hi with hi | hi
      · exact Finset.disjoint_left.mp dis hi hiD
      · exact (hu hi).2 (Finset.mem_union_right _ hiD)
  obtain ⟨t, ⟨size, bad⟩, near, dis⟩ := hd D hD ex
  exact ⟨t, size, near, bad, dis⟩

end InfiniteFamilies
