import InfiniteFamilies.PoolPadding

/-! Obtain deletion thresholds from coverage of short tests and a spacing
bound. Padding with a finite set of late labels preserves every threshold
of an eventually constant monotone sequence. -/

namespace InfiniteFamilies

/-- Read the optimal test length directly from the surviving indices. -/
def TraceThreshold (T : Branch → Set ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ (e : ℕ ↪ ℕ) (D : Finset ℕ) (k : ℕ),
    (∃ t : Finset ℕ, t.card ≤ k ∧ (∀ i ∈ t, e i ∉ D) ∧ ∀ b, ¬ (t : Set ℕ) ⊆ T b) ↔
      ∃ i, e i ∉ D ∧ g i < k

/-- A surviving index i provides a certificate with g i later points.
Take sufficiently large gaps so no trace containing i can cover them all. -/
theorem traceThreshold_of_spacing {T : Branch → Set ℕ} {g : ℕ → ℕ} (s : ℕ → ℕ)
    (cover : ∀ t : Finset ℕ, (∀ i ∈ t, t.card ≤ g i) → ∃ b, (t : Set ℕ) ⊆ T b)
    (sparse : ∀ b i, i ∈ T b → ∀ u : Finset ℕ, (u : Set ℕ) ⊆ T b →
      (∀ j ∈ u, ∀ l ∈ u, j < l → j + s (g i) ≤ l) → u.card ≤ g i) :
    TraceThreshold T g := by
  intro e D k
  constructor
  · rintro ⟨t, ht, hd, hbad⟩
    by_contra! h
    obtain ⟨b, hb⟩ := cover t fun i hi => ht.trans (h i (hd i hi))
    exact hbad b hb
  · rintro ⟨i, hi, hk⟩
    let d := s (g i) + 1
    let a (j : ℕ) := i + d * j
    have ha : StrictMono a := fun _ _ h =>
      Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h (Nat.succ_pos _)) _
    have hfin := (D.finite_toSet.preimage (e.injective.comp ha.injective).injOn).insert 0
    obtain ⟨v, hv, hcard⟩ := (Set.infinite_univ.sdiff hfin).exists_subset_card_eq (g i)
    let u := insert 0 v
    have hzero : 0 ∈ u := Finset.mem_insert_self _ _
    have hu : (u.image a).card = g i + 1 := by
      have hn : 0 ∉ v := fun h => (hv h).2 (Set.mem_insert _ _)
      rw [Finset.card_image_of_injective _ ha.injective, Finset.card_insert_of_notMem hn, hcard]
    refine ⟨u.image a, hu.le.trans hk, ?_, fun b hb => ?_⟩
    · intro j hj
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hj
      rcases Finset.mem_insert.mp hl with rfl | hl
      · simpa [a] using hi
      · exact fun hm => (hv hl).2 (Set.mem_insert_of_mem _ hm)
    · have hbi : i ∈ T b := hb (by simpa [a] using Finset.mem_image_of_mem a hzero)
      have hbound := sparse b i hbi _ hb (by
        intro j hj l hl hjl
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hl
        have hstep : a (r+1) ≤ a q := ha.monotone (ha.lt_iff_lt.mp hjl)
        simp only [a, Nat.mul_succ] at hstep ⊢
        unfold d at *
        omega)
      omega

/-- In the constant tail of g, forbidding an additional finite set never
changes whether an index below the cost threshold survives. -/
theorem TraceThreshold.pad {T P : Branch → Set ℕ} {g : ℕ → ℕ} (h : TraceThreshold T g)
    (B : Finset ℕ) (ht : ∀ b, T b ⊆ P b) (hp : ∀ b, P b ⊆ T b ∪ ↑B)
    (tail : ∀ i ∈ B, ∀ j, g j ≤ g i) :
    TraceThreshold P g := by
  intro e D k
  constructor
  · rintro ⟨t, hk, hd, hn⟩
    exact (h e D k).mp ⟨t, hk, hd, fun b hs => hn b (hs.trans (ht b))⟩
  · rintro ⟨i, hi, hk⟩
    let E := D ∪ B.image e
    have hex : ∃ j, e j ∉ E ∧ g j < k := by
      by_cases hb : i ∈ B
      · obtain ⟨_, ⟨j, rfl⟩, hj⟩ :=
          (Set.infinite_range_of_injective e.injective).exists_notMem_finset E
        exact ⟨j, hj, (tail i hb j).trans_lt hk⟩
      · exact ⟨i, fun he => (Finset.mem_union.mp he).elim hi
          (fun hm => hb (by simpa using hm)), hk⟩
    obtain ⟨t, ht', hav, hn⟩ := (h e E k).mpr hex
    refine ⟨t, ht', fun j hj hD => hav j hj (Finset.mem_union_left _ hD), ?_⟩
    intro b hs
    apply hn b
    intro j hj
    exact (hp b (hs hj)).resolve_right fun hB =>
      hav j hj (Finset.mem_union_right _ (Finset.mem_image_of_mem e hB))

end InfiniteFamilies
