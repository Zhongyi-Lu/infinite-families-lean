import InfiniteFamilies.DeltaRoot

/-!
A bounded closed family covering all small tests on a fixed tail while
respecting an arbitrary infinite set of permitted support sizes. Each
new interval starts with the least test label still uncovered.
-/

namespace InfiniteFamilies

variable {S : Set ℕ}

/-- All pieces with index beyond a fixed coordinate agree with the root
there. Any other limit must already be in a finite union of pieces. -/
theorem closed_layer_union (x : Branch) (Y : ℕ → Set Branch)
    (hc : ∀ i, IsClosed (Y i)) (h : ∀ i, ∀ y ∈ Y i, ∀ j < i, y j = x j) :
    IsClosed (insert x (⋃ i, Y i)) := by
  apply isClosed_of_closure_subset
  intro b hb
  by_cases he : b = x
  · exact Or.inl he
  right
  obtain ⟨j, hj⟩ := not_forall.mp (mt funext he)
  have hfin := (Set.finite_Iic j).isClosed_biUnion (fun i _ => hc i)
  have mem : b ∈ closure (⋃ i ∈ Set.Iic j, Y i) := by
    apply closure_iff_finite_agreement.mpr
    intro W hw
    obtain ⟨a, ha, agree⟩ := closure_iff_finite_agreement.mp hb _ (hw.insert j)
    have ne : a j ≠ x j := (agree j (Set.mem_insert _ _)).symm ▸ hj
    rcases ha with rfl | ha
    · exact (ne rfl).elim
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    have hij : i ≤ j := le_of_not_gt fun hji => ne (h i a hi j hji)
    exact ⟨a, Set.mem_iUnion₂.mpr ⟨i, hij, hi⟩,
      fun k hk => agree k (Set.mem_insert_of_mem _ hk)⟩
  rw [hfin.closure_eq] at mem
  obtain ⟨i, _, hi⟩ := Set.mem_iUnion₂.mp mem
  exact Set.mem_iUnion.mpr ⟨i, hi⟩

/-- The root has already been padded to an allowed size. The index n
starts the free tail and k is the remaining test size. -/
private def TailLayerAt (S : Set ℕ) (F : Finset ℕ) (n k M : ℕ) (Y : Set Branch) : Prop :=
  IsClosed Y ∧ (F : Set ℕ).boolIndicator ∈ Y ∧
  (∀ b ∈ Y, ({i | b i = true} : Set ℕ).Finite ∧
    ({i | b i = true} : Set ℕ).ncard ≤ M ∧ ({i | b i = true} : Set ℕ).ncard ∈ S ∧
    ∀ i < n, b i = true ↔ i ∈ F) ∧
  ∀ t : Finset ℕ, t.card ≤ k → (∀ i ∈ t, n ≤ i) →
    ∃ b ∈ Y, (t : Set ℕ) ⊆ {i | b i = true}

private theorem pad_card_bound {F : Finset ℕ} {s q n : ℕ} (hs : F.card = s)
    (hlt : s < q) (hf : ∀ i ∈ F, i < n) :
    (F ∪ Finset.Ico n (n + (q-s))).card = q ∧
    ∀ i ∈ F ∪ Finset.Ico n (n + (q-s)), i < n + (q-s) := by
  have hd : Disjoint F (Finset.Ico n (n + (q-s))) :=
    Finset.disjoint_left.mpr fun i hi hi' => (hf i hi).not_ge (Finset.mem_Ico.mp hi').1
  constructor
  · rw [Finset.card_union_of_disjoint hd, hs, Nat.card_Ico]
    omega
  · intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact (hf i hi).trans_le (Nat.le_add_right _ _)
    · exact (Finset.mem_Ico.mp hi).2

private theorem cover_padded {F t : Finset ℕ} {n m k M : ℕ} {Y : Set Branch}
    (h : TailLayerAt S (F ∪ Finset.Ico n m) m k M Y)
    (late : ∀ i ∈ t, n ≤ i) (ht : (t.filter (m ≤ ·)).card ≤ k) :
    ∃ b ∈ Y, (t : Set ℕ) ⊆ {i | b i = true} := by
  obtain ⟨b, hb, sub⟩ := h.2.2.2 _ ht (fun _ hi => (Finset.mem_filter.mp hi).2)
  refine ⟨b, hb, fun i hi => ?_⟩
  rcases lt_or_ge i m with hlt | hge
  · exact ((h.2.2.1 b hb).2.2.2 i hlt).mpr
      (Finset.mem_union.mpr (Or.inr (Finset.mem_Ico.mpr ⟨late i hi, hlt⟩)))
  · exact sub (Finset.mem_filter.mpr ⟨hi, hge⟩)

private theorem root_layer_data {F : Finset ℕ} {n M : ℕ}
    (hs : F.card ∈ S) (hm : F.card ≤ M) :
    let b := (F : Set ℕ).boolIndicator
    ({i | b i = true} : Set ℕ).Finite ∧
      ({i | b i = true} : Set ℕ).ncard ≤ M ∧ ({i | b i = true} : Set ℕ).ncard ∈ S ∧
      ∀ i < n, b i = true ↔ i ∈ F := by
  dsimp only
  rw [show {i | (F : Set ℕ).boolIndicator i = true} = F from
    Set.preimage_boolIndicator_true _, Set.ncard_coe_finset]
  exact ⟨F.finite_toSet, hm, hs, fun i _ => ((F : Set ℕ).mem_iff_boolIndicator i).symm⟩

/-- The bound is uniform over the whole prefix and over the starting
point. Its only inputs are the current size and remaining test budget. -/
private theorem exists_tail_layer_at (hS : S.Infinite) (k s : ℕ) (hs : s ∈ S) :
    ∃ M, ∀ (F : Finset ℕ) (n : ℕ), F.card = s → (∀ i ∈ F, i < n) →
      ∃ Y, TailLayerAt S F n k M Y := by
  induction k generalizing s with
  | zero =>
    refine ⟨s, fun F n hf _ => ⟨{(F : Set ℕ).boolIndicator}, isClosed_singleton, rfl, ?_, ?_⟩⟩
    · rintro _ rfl
      exact root_layer_data (hf.symm ▸ hs) hf.le
    · intro t ht _
      rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ht), Finset.coe_empty]
      exact ⟨_, rfl, Set.empty_subset _⟩
  | succ k ih =>
    obtain ⟨q, hq, hlt⟩ := hS.exists_gt s
    obtain ⟨M, bound⟩ := ih q hq
    refine ⟨max s M, fun F n hf hfn => ?_⟩
    let j (i : ℕ) := max n i
    let m (i : ℕ) := j i + (q - s)
    have jm (i : ℕ) : j i < m i := Nat.lt_add_of_pos_right (Nat.sub_pos_of_lt hlt)
    have step (i : ℕ) : ∃ Y, TailLayerAt S (F ∪ Finset.Ico (j i) (m i)) (m i) k M Y := by
      have data := pad_card_bound hf hlt (n := j i)
        (fun a ha => (hfn a ha).trans_le (le_max_left _ _))
      exact bound _ _ data.1 data.2
    choose Y hY using step
    let x := (F : Set ℕ).boolIndicator
    have agree (i) (b) (hb : b ∈ Y i) (a) (ha : a < j i) : b a = true ↔ a ∈ F := by
      rw [((hY i).2.2.1 b hb).2.2.2 a (ha.trans (jm i)), Finset.mem_union]
      exact or_iff_left (fun h => ha.not_ge (Finset.mem_Ico.mp h).1)
    refine ⟨insert x (⋃ i, Y i), closed_layer_union x Y (fun i => (hY i).1) ?_,
      Set.mem_insert _ _, ?_, ?_⟩
    · intro i b hb a ha
      exact Bool.eq_iff_iff.mpr ((agree i b hb a (ha.trans_le (le_max_right _ _))).trans
        ((F : Set ℕ).mem_iff_boolIndicator a))
    · rintro b (rfl | hb)
      · exact root_layer_data (hf.symm ▸ hs) (hf.le.trans (le_max_left _ _))
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hb
        obtain ⟨fin, le, mem, _⟩ := (hY i).2.2.1 b hi
        exact ⟨fin, le.trans (le_max_right _ _), mem,
          fun a ha => agree i b hi a (ha.trans_le (le_max_left _ _))⟩
    · intro t ht late
      rcases t.eq_empty_or_nonempty with rfl | ne
      · exact ⟨x, Set.mem_insert _ _, by simp⟩
      let i := t.min' ne
      have hit : i ∈ t := t.min'_mem ne
      have ji : j i = i := max_eq_right (late i hit)
      have cnt : (t.filter (m i ≤ ·)).card ≤ k := by
        have sub : t.filter (m i ≤ ·) ⊆ t.erase i := by
          intro a ha
          obtain ⟨ha, he⟩ := Finset.mem_filter.mp ha
          exact Finset.mem_erase.mpr ⟨((lt_of_eq_of_lt ji.symm (jm i)).trans_le he).ne', ha⟩
        apply (Finset.card_le_card sub).trans
        rw [Finset.card_erase_of_mem hit]
        omega
      obtain ⟨b, hb, hsub⟩ := cover_padded (hY i)
        (fun a ha => ji.symm ▸ t.min'_le a ha) cnt
      exact ⟨b, Or.inr (Set.mem_iUnion.mpr ⟨i, hb⟩), hsub⟩

/-- Match A below n, then leave a gap up to any chosen d. The size bound
does not depend on the length of the gap. -/
theorem exists_delayed_layer (hS : S.Infinite) (A : Set ℕ) (n : ℕ) :
    ∃ M : ℕ, ∀ d : ℕ, n ≤ d → ∃ Y : Set Branch, IsClosed Y ∧
      (∀ b ∈ Y, ({i | b i = true} : Set ℕ).ncard ≤ M) ∧
      (∀ b ∈ Y, ({i | b i = true} : Set ℕ).Finite ∧
        ({i | b i = true} : Set ℕ).ncard ∈ S ∧ ∀ i < d, b i = true ↔ (i < n ∧ i ∈ A)) ∧
      ∀ t : Finset ℕ, t.card ≤ n → (∀ i ∈ t, d ≤ i) →
        ∃ b ∈ Y, (t : Set ℕ) ⊆ {i | b i = true} := by
  classical
  let F := (Finset.range n).filter fun i => i ∈ A
  obtain ⟨q, hq, hlt⟩ := hS.exists_gt F.card
  obtain ⟨M, bound⟩ := exists_tail_layer_at hS n q hq
  refine ⟨M, fun d hd => ?_⟩
  let m := d + (q - F.card)
  have data := pad_card_bound (F := F) (n := d) rfl hlt
    (fun _ hi => (Finset.mem_range.mp (Finset.mem_filter.mp hi).1).trans_le hd)
  obtain ⟨Y, hY⟩ := bound _ m data.1 data.2
  refine ⟨Y, hY.1, fun b hb => (hY.2.2.1 b hb).2.1, ?_, ?_⟩
  · intro b hb
    obtain ⟨fin, _, mem, agree⟩ := hY.2.2.1 b hb
    refine ⟨fin, mem, fun i hi => ?_⟩
    rw [agree i (hi.trans_le (Nat.le_add_right _ _)), Finset.mem_union,
      or_iff_left (fun h => hi.not_ge (Finset.mem_Ico.mp h).1)]
    simp only [F, Finset.mem_filter, Finset.mem_range]
  · intro t ht late
    exact cover_padded hY late ((Finset.card_filter_le _ _).trans ht)

/-- Realize a fixed finite prefix and cover all tests of size at most n
beyond it. The family is closed, uniformly bounded in size, and every
size, including that of each limit point, belongs to S. -/
theorem exists_tail_layer (hS : S.Infinite) (A : Set ℕ) (n : ℕ) :
    ∃ Y : Set Branch, IsClosed Y ∧
      (∃ M, ∀ b ∈ Y, ({i | b i = true} : Set ℕ).ncard ≤ M) ∧
      (∀ b ∈ Y, ({i | b i = true} : Set ℕ).Finite ∧
        ({i | b i = true} : Set ℕ).ncard ∈ S ∧ ∀ i < n, b i = true ↔ i ∈ A) ∧
      ∀ t : Finset ℕ, t.card ≤ n → (∀ i ∈ t, n ≤ i) →
        ∃ b ∈ Y, (t : Set ℕ) ⊆ {i | b i = true} := by
  obtain ⟨M, hm⟩ := exists_delayed_layer hS A n
  obtain ⟨Y, hc, hb, hp, cov⟩ := hm n le_rfl
  refine ⟨Y, hc, ⟨M, hb⟩, fun b h => ?_, cov⟩
  obtain ⟨fin, mem, agree⟩ := hp b h
  exact ⟨fin, mem, fun i hi => (agree i hi).trans (and_iff_right hi)⟩

end InfiniteFamilies
