import InfiniteFamilies.TraceThreshold

/-! Common initial labels change trace cardinalities but carry no information
about the target. The old enumeration survives on the tail of the new one. -/

namespace InfiniteFamilies

/-- Add exactly m common labels to every trace. Deleting any of the new
labels has no effect on the optimal test length, even for unbounded g. -/
theorem exists_shift_trace {T : Branch → Set ℕ} {g : ℕ → ℕ}
    (ht : ClopenTests T) (hf : ∀ b, (T b).Finite) (h : TraceThreshold T g) (m : ℕ) :
    ∃ (P : Branch → Set ℕ) (a : ℕ ↪ ℕ), ClopenTests P ∧ (∀ b, (P b).Finite) ∧
      (∀ b, (P b).ncard = m + (T b).ncard) ∧
      (∀ e : ℕ ↪ ℕ, (Set.range e \ Set.range (a.trans e)).Finite ∧
        (Set.range e \ Set.range (a.trans e)).ncard = m) ∧
      ∀ (e : ℕ ↪ ℕ) (D : Finset ℕ) (k : ℕ),
        (∃ t : Finset ℕ, t.card ≤ k ∧ (∀ i ∈ t, e i ∉ D) ∧ ∀ b, ¬ (t : Set ℕ) ⊆ P b) ↔
          ∃ i, (a.trans e) i ∉ D ∧ g i < k := by
  let a : ℕ ↪ ℕ := ⟨fun i => m + i, fun _ _ he => Nat.add_left_cancel he⟩
  let P (b : Branch) := Set.Iio m ∪ a '' T b
  have head := Set.finite_Iio m
  have card : (Set.Iio m).ncard = m := by
    rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  have tail (i : ℕ) : m ≤ a i := Nat.le_add_right _ _
  have split (i : ℕ) : i < m ∨ ∃ j, a j = i := by
    rcases lt_or_ge i m with hi | hi
    · exact Or.inl hi
    · exact Or.inr ⟨i - m, Nat.add_sub_of_le hi⟩
  have mem (b : Branch) (i : ℕ) : a i ∈ P b ↔ i ∈ T b := by
    unfold P
    rw [Set.mem_union]
    constructor
    · intro hm
      obtain ⟨j, hj, he⟩ := hm.resolve_left (not_lt.mpr (tail i))
      exact a.injective he ▸ hj
    · exact fun hi => Or.inr ⟨i, hi, rfl⟩
  refine ⟨P, a, ?_, fun b => head.union ((hf b).image _), ?_, ?_, ?_⟩
  · intro i
    rcases split i with hi | ⟨j, rfl⟩
    · have eq : {b | i ∈ P b} = Set.univ := Set.eq_univ_of_forall fun _ => Or.inl hi
      rw [eq]
      exact isClopen_univ
    · simpa only [mem] using ht j
  · intro b
    have dis : Disjoint (Set.Iio m) (a '' T b) := by
      apply Set.disjoint_left.mpr
      rintro _ hi ⟨j, _, rfl⟩
      exact (not_lt.mpr (tail j)) hi
    unfold P
    rw [Set.ncard_union_eq dis head ((hf b).image _), card,
      Set.ncard_image_of_injective _ a.injective]
  · intro e
    have eq : Set.range e \ Set.range (a.trans e) = e '' Set.Iio m := by
      ext x
      constructor
      · rintro ⟨⟨i, rfl⟩, hi⟩
        rcases split i with hlt | ⟨j, rfl⟩
        · exact ⟨i, hlt, rfl⟩
        · exact (hi ⟨j, rfl⟩).elim
      · rintro ⟨i, hi, rfl⟩
        refine ⟨Set.mem_range_self _, ?_⟩
        rintro ⟨j, hj⟩
        have heq : a j = i := e.injective hj
        exact (not_lt.mpr (tail j)) (heq.symm ▸ hi)
    rw [eq, Set.ncard_image_of_injective _ e.injective, card]
    exact ⟨head.image _, rfl⟩
  · intro e D k
    rw [← h (a.trans e) D k]
    constructor
    · rintro ⟨t, hk, hd, bad⟩
      let u := t.preimage a a.injective.injOn
      have maps (i : ℕ) : i ∈ u ↔ a i ∈ t := Finset.mem_preimage
      refine ⟨u, (Finset.card_le_card_of_injOn a
        (fun i hi => (maps i).mp hi) a.injective.injOn).trans hk,
        fun i hi => hd _ ((maps i).mp hi), fun b hb => bad b ?_⟩
      intro i hi
      rcases split i with hlt | ⟨j, rfl⟩
      · exact Or.inl hlt
      · exact (mem b j).mpr (hb ((maps j).mpr hi))
    · rintro ⟨u, hk, hd, bad⟩
      refine ⟨u.image a, Finset.card_image_le.trans hk, ?_, fun b hb => bad b ?_⟩
      · intro i hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        exact hd j hj
      · intro i hi
        exact (mem b i).mp (hb (Finset.mem_image_of_mem a hi))

end InfiniteFamilies
