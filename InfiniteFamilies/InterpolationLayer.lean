import InfiniteFamilies.TailLayer

/-!
Interpolation layers with a prescribed infinite set of padding labels.
The freely chosen labels increase along each branch, but can lie below
earlier padding. This allows every short test to be covered while making
the child families converge to the padded parent.
-/

namespace InfiniteFamilies

variable {S P : Set ℕ}

/-- Pad a finite support without changing any coordinate before the cutoff. -/
private theorem pad_from_pool (hp : P.Infinite) (F : Finset ℕ) (d q : ℕ) (hf : F.card ≤ q) :
    ∃ B : Finset ℕ, B.card = q ∧ F ⊆ B ∧
      ∀ i ∈ B, i ∈ F ∨ (d ≤ i ∧ i ∈ P) := by
  obtain ⟨A, ha, hcard⟩ :=
    (hp.sdiff (F.finite_toSet.union (Set.finite_Iio d))).exists_subset_card_eq (q - F.card)
  have dis : Disjoint F A := Finset.disjoint_left.mpr fun _ h h' => (ha h').2 (Or.inl h)
  refine ⟨F ∪ A, ?_, Finset.subset_union_left, fun i hi => ?_⟩
  · rw [Finset.card_union_of_disjoint dis, hcard, Nat.add_sub_of_le hf]
  · rcases Finset.mem_union.mp hi with hi | hi
    · exact Or.inl hi
    · exact Or.inr ⟨le_of_not_gt fun h => (ha hi).2 (Or.inr h), (ha hi).1⟩

/-- The seed F may contain points beyond d. Only points newly added to F
are charged against the remaining allowance of k free labels. -/
private def PoolRow (S P : Set ℕ) (F : Finset ℕ) (d k M : ℕ) (b : Branch) : Prop :=
  ({i | b i = true} : Set ℕ).Finite ∧ ({i | b i = true} : Set ℕ).ncard ≤ M ∧
  ({i | b i = true} : Set ℕ).ncard ∈ S ∧ (F : Set ℕ) ⊆ {i | b i = true} ∧
  ∃ t : Finset ℕ, t.card ≤ k ∧
    ∀ i, b i = true → i ∈ F ∨ (d ≤ i ∧ (i ∈ P ∨ i ∈ t))

private theorem pool_root {F B : Finset ℕ} {d k M : ℕ}
    (hs : B.card ∈ S) (le : B.card ≤ M) (sub : F ⊆ B)
    (pad : ∀ i ∈ B, i ∈ F ∨ (d ≤ i ∧ i ∈ P)) :
    PoolRow S P F d k M (B : Set ℕ).boolIndicator := by
  unfold PoolRow
  rw [show {i | (B : Set ℕ).boolIndicator i = true} = B from
    Set.preimage_boolIndicator_true _, Set.ncard_coe_finset]
  refine ⟨B.finite_toSet, le, hs, sub, ∅, Nat.zero_le _, fun i hi => ?_⟩
  exact (pad i (((B : Set ℕ).mem_iff_boolIndicator i).mpr hi)).imp_right
    fun h => ⟨h.1, Or.inl h.2⟩

private def PoolTree (S P : Set ℕ) (F : Finset ℕ) (d k M : ℕ) (Y : Set Branch) : Prop :=
  IsClosed Y ∧ (∀ b ∈ Y, PoolRow S P F d k M b) ∧
  ∀ t : Finset ℕ, t.card ≤ k → (∀ i ∈ t, d ≤ i) →
    ∃ b ∈ Y, (t : Set ℕ) ⊆ {i | b i = true}

/-- A single size bound works for every starting support of size at most s
and for every infinite padding pool P. -/
private theorem exists_pool_tree (hS : S.Infinite) (k s : ℕ) :
    ∃ M : ℕ, ∀ P : Set ℕ, P.Infinite → ∀ (d : ℕ) (F : Finset ℕ), F.card ≤ s →
      ∃ Y : Set Branch, PoolTree S P F d k M Y := by
  induction k generalizing s with
  | zero =>
    obtain ⟨q, hq, hgt⟩ := hS.exists_gt s
    refine ⟨q, fun P hp d F hf => ?_⟩
    obtain ⟨B, card, sub, pad⟩ := pad_from_pool hp F d q (hf.trans hgt.le)
    refine ⟨{(B : Set ℕ).boolIndicator}, isClosed_singleton, ?_, fun t ht _ => ?_⟩
    · rintro _ rfl
      exact pool_root (card.symm ▸ hq) card.le sub pad
    · rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ht), Finset.coe_empty]
      exact ⟨_, rfl, Set.empty_subset _⟩
  | succ k ih =>
    obtain ⟨q, hq, hgt⟩ := hS.exists_gt s
    obtain ⟨M, available⟩ := ih (q + 1)
    refine ⟨max q M, fun P hp d F hf => ?_⟩
    obtain ⟨B, card, sub, pad⟩ := pad_from_pool hp F d q (hf.trans hgt.le)
    let j (i : ℕ) := max d i
    have step (i : ℕ) : ∃ Y, PoolTree S P (insert (j i) B) (j i + 1) k M Y :=
      available P hp _ _ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ card.le))
    choose Y hY using step
    let x := (B : Set ℕ).boolIndicator
    refine ⟨insert x (⋃ i, Y i), closed_layer_union x Y (fun i => (hY i).1) ?_, ?_, ?_⟩
    · intro i b hb a ha
      have lt : a < j i := ha.trans_le (le_max_right _ _)
      obtain ⟨_, _, _, incl, t, _, added⟩ := (hY i).2.1 b hb
      apply Bool.eq_iff_iff.mpr
      refine Iff.trans ?_ ((B : Set ℕ).mem_iff_boolIndicator a)
      constructor
      · intro h
        rcases added a h with mem | late
        · exact (Finset.mem_insert.mp mem).resolve_left lt.ne
        · exact (lt.not_ge (Nat.le_of_succ_le late.1)).elim
      · exact fun h => incl (Finset.mem_insert_of_mem h)
    · rintro b (rfl | hb)
      · exact pool_root (card.symm ▸ hq) (card.le.trans (le_max_left _ _)) sub pad
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hb
      obtain ⟨fin, le, mem, incl, t, ht, added⟩ := (hY i).2.1 b hi
      refine ⟨fin, le.trans (le_max_right _ _), mem,
        fun _ ha => incl (Finset.mem_insert_of_mem (sub ha)), insert (j i) t,
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ht), fun a ha => ?_⟩
      have late : d ≤ j i := le_max_left _ _
      rcases added a ha with old | ⟨high, free⟩
      · rcases Finset.mem_insert.mp old with rfl | old
        · exact Or.inr ⟨late, Or.inr (Finset.mem_insert_self _ _)⟩
        · exact (pad a old).imp_right fun h => ⟨h.1, Or.inl h.2⟩
      · exact Or.inr ⟨late.trans (Nat.le_of_succ_le high),
          free.imp_right fun h => Finset.mem_insert_of_mem h⟩
    · intro t ht late
      rcases t.eq_empty_or_nonempty with rfl | ne
      · exact ⟨x, Set.mem_insert _ _, by simp⟩
      let i := t.min' ne
      have hit : i ∈ t := t.min'_mem ne
      have ji : j i = i := max_eq_right (late i hit)
      have cnt : (t.erase i).card ≤ k := by
        rw [Finset.card_erase_of_mem hit]
        omega
      have rest (a) (ha : a ∈ t.erase i) : j i + 1 ≤ a := by
        obtain ⟨hne, hat⟩ := Finset.mem_erase.mp ha
        rw [ji]
        exact Nat.succ_le_of_lt (lt_of_le_of_ne (t.min'_le a hat) hne.symm)
      obtain ⟨b, hb, cover⟩ := (hY i).2.2 _ cnt rest
      refine ⟨b, Or.inr (Set.mem_iUnion.mpr ⟨i, hb⟩), fun a ha => ?_⟩
      by_cases eq : a = i
      · exact ((hY i).2.1 b hb).2.2.2.1 (Finset.mem_insert.mpr (Or.inl (eq.trans ji.symm)))
      · exact cover (Finset.mem_erase.mpr ⟨eq, ha⟩)

/-- Fix an initial pattern and cover all compatible short tests. Every
support has a permitted size and uses at most k tail labels outside P.
The support bound is chosen before the pool, the cutoff and the pattern. -/
theorem exists_interpolation_layer {S : Set ℕ} (hS : S.Infinite) (k : ℕ) :
    ∃ M : ℕ, ∀ (P : Set ℕ), P.Infinite → ∀ (d : ℕ) (F : Finset ℕ),
      F.card ≤ k → (∀ i ∈ F, i < d) → ∃ Y : Set Branch, IsClosed Y ∧
        (∀ b ∈ Y, ({i | b i = true} : Set ℕ).Finite ∧
          ({i | b i = true} : Set ℕ).ncard ≤ M ∧ ({i | b i = true} : Set ℕ).ncard ∈ S ∧
          (∀ i < d, b i = true → i ∈ F) ∧
          ∃ t : Finset ℕ, t.card ≤ k ∧ ∀ i ≥ d, b i = true → i ∈ P ∨ i ∈ t) ∧
        ∀ t : Finset ℕ, t.card ≤ k → (∀ i ∈ t, i < d → i ∈ F) →
          ∃ b ∈ Y, (t : Set ℕ) ⊆ {i | b i = true} := by
  obtain ⟨M, tree⟩ := exists_pool_tree hS k k
  refine ⟨M, fun P hp d F hf early => ?_⟩
  obtain ⟨Y, hc, rows, cov⟩ := tree P hp d F hf
  refine ⟨Y, hc, fun b hb => ?_, fun t ht agree => ?_⟩
  · obtain ⟨fin, le, mem, _, t, ht, added⟩ := rows b hb
    refine ⟨fin, le, mem, fun i hi h => ?_, t, ht, fun i hi h => ?_⟩
    · exact (added i h).resolve_right fun late => hi.not_ge late.1
    · exact ((added i h).resolve_left fun he => (early i he).not_ge hi).2
  · obtain ⟨b, hb, sub⟩ := cov (t.filter (d ≤ ·)) ((Finset.card_filter_le _ _).trans ht)
      (fun _ h => (Finset.mem_filter.mp h).2)
    refine ⟨b, hb, fun i hi => ?_⟩
    rcases lt_or_ge i d with h | h
    · exact (rows b hb).2.2.2.1 (agree i hi h)
    · exact sub (Finset.mem_filter.mpr ⟨hi, h⟩)

end InfiniteFamilies
