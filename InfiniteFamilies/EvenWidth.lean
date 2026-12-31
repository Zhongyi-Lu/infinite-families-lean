import InfiniteFamilies.EvenTrace
import Mathlib.Data.Nat.Find

/-! Positive width when each outside trace is a union of disjoint adjacent pairs. -/

namespace InfiniteFamilies

/- A given surviving index and arbitrarily many larger surviving indices
of the same parity. Each adjacent pair can contain at most one chosen index. -/
private theorem spaced_test (e : ℕ ↪ ℕ) (D : Finset ℕ) {i : ℕ} (hd : e i ∉ D) (m : ℕ) :
    ∃ t : Finset ℕ, t.card = m + 1 ∧ (∀ j ∈ t, e j ∉ D) ∧
      i ∈ t ∧ ∀ j ∈ t, j % 2 = i % 2 := by
  let a (j : ℕ) := i + 2 * j
  have ha : Function.Injective a := by
    intro j l h
    unfold a at h
    omega
  have hfin := (D.finite_toSet.preimage (e.injective.comp ha).injOn).insert 0
  obtain ⟨s, hs, hcard⟩ := (Set.infinite_univ.sdiff hfin).exists_subset_card_eq m
  have hn : 0 ∉ s := fun h => (hs h).2 (Set.mem_insert _ _)
  refine ⟨(insert 0 s).image a, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ ha, Finset.card_insert_of_notMem hn, hcard]
  · intro j hj
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hj
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact hd
    · exact fun hm => (hs hl).2 (Set.mem_insert_of_mem _ hm)
  · exact Finset.mem_image.mpr ⟨0, Finset.mem_insert_self _ _, rfl⟩
  · intro j hj
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hj
    unfold a
    omega

/-- The least surviving index determines the optimum for any finite deletion.
Its parity gives an offset imitating every smaller test. Conversely, a test
on one parity class forces as many distinct pairs as it has labels. -/
theorem even_deletion_threshold {g : ℕ → ℕ} (hg : Monotone g) (T : Branch → Set ℕ)
    (hr : ∀ s : Set ℕ, s ∈ Set.range T ↔ ∃ p : ℕ, p ≤ 1 ∧
      ∃ S ∈ capacityFamily (fun j => g (p + 2 * j)), s = pairedTrace p S)
    (e : ℕ ↪ ℕ) (D : Finset ℕ) (k : ℕ) :
    (∃ t : Finset ℕ, t.card ≤ k ∧ (∀ i ∈ t, e i ∉ D) ∧ ∀ b, ¬ (t : Set ℕ) ⊆ T b) ↔
      ∃ i, e i ∉ D ∧ g i < k := by
  constructor
  · rintro ⟨t, ht, havoid, hbad⟩
    have hex : ∃ i, e i ∉ D := by
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ :=
        (Set.infinite_range_of_injective e.injective).exists_notMem_finset D
      exact ⟨i, hi⟩
    let r := Nat.find hex
    refine ⟨r, Nat.find_spec hex, lt_of_not_ge ?_⟩
    intro hk
    let p := r % 2
    let q (i : ℕ) := (i - p) / 2
    have block (i : ℕ) (hi : i ∈ t) :
        r ≤ p + 2 * q i ∧ (i = p + 2 * q i ∨ i = p + 2 * q i + 1) := by
      have hri : r ≤ i := Nat.find_min' hex (havoid i hi)
      unfold q p
      omega
    have hcap : (↑(t.image q) : Set ℕ) ∈ capacityFamily (fun j => g (p + 2 * j)) := by
      apply (capacityFamily_finset _ _).mpr
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.card_image_le.trans (ht.trans (hk.trans (hg (block i hi).1)))
    obtain ⟨b, hb⟩ := (hr _).mpr
      ⟨p, by unfold p; omega, ↑(t.image q), hcap, rfl⟩
    apply hbad b
    rw [hb]
    exact fun i hi => ⟨q i, Finset.mem_image_of_mem q hi, (block i hi).2⟩
  · rintro ⟨i, hd, hk⟩
    obtain ⟨t, ht, havoid, hi, parity⟩ := spaced_test e D hd (g i)
    refine ⟨t, ht ▸ hk, havoid, ?_⟩
    intro b hb
    obtain ⟨p, _, S, hS, he⟩ := (hr (T b)).mp (Set.mem_range_self b)
    rw [he] at hb
    let q (j : ℕ) := (j - p) / 2
    have block (j : ℕ) (hj : j ∈ t) :
        q j ∈ S ∧ p + 2 * q j ≤ j ∧ j ≤ p + 2 * q j + 1 := by
      obtain ⟨l, hl, heq⟩ := hb hj
      have eq : q j = l := by unfold q; omega
      rw [eq]
      exact ⟨hl, by omega, by omega⟩
    have hinj : Set.InjOn q (t : Set ℕ) := by
      intro j hj l hl heq
      have hj' := (block j hj).2
      have hl' := (block l hl).2
      have hpar := (parity j hj).trans (parity l hl).symm
      omega
    have hsub : (↑(t.image q) : Set ℕ) ⊆ S := by
      intro l hl
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hl
      exact (block j hj).1
    have bound := (hS (t.image q) hsub (q i) (Finset.mem_image_of_mem q hi)).trans
      (hg (block i hi).2.1)
    rw [Finset.card_image_of_injOn hinj, ht] at bound
    exact Nat.not_succ_le_self _ bound

/-- Among deletions of at most `r` labels, erasing the first `r` is worst. -/
theorem even_width_threshold {g : ℕ → ℕ} (hg : Monotone g) (T : Branch → Set ℕ)
    (hr : ∀ s : Set ℕ, s ∈ Set.range T ↔ ∃ p : ℕ, p ≤ 1 ∧
      ∃ S ∈ capacityFamily (fun j => g (p + 2 * j)), s = pairedTrace p S)
    (e : ℕ ↪ ℕ) (r k : ℕ) :
    (∀ D : Finset ℕ, D.card ≤ r → ∃ t : Finset ℕ, t.card ≤ k ∧
      (∀ i ∈ t, e i ∉ D) ∧ ∀ b, ¬ (t : Set ℕ) ⊆ T b) ↔ g r < k := by
  simp only [even_deletion_threshold hg T hr e]
  constructor
  · intro h
    obtain ⟨i, hi, hk⟩ := h ((Finset.range r).image e)
      (by rw [Finset.card_image_of_injective _ e.injective, Finset.card_range])
    have hri : r ≤ i := le_of_not_gt fun hil =>
      hi (Finset.mem_image_of_mem e (Finset.mem_range.mpr hil))
    exact lt_of_le_of_lt (hg hri) hk
  · intro hk D hd
    have hlt : D.card < ((Finset.range (r + 1)).image e).card := by
      rw [Finset.card_image_of_injective _ e.injective, Finset.card_range]
      exact Nat.lt_succ_of_le hd
    obtain ⟨_, hj, hD⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact ⟨i, hD, lt_of_le_of_lt (hg (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) hk⟩

end InfiniteFamilies
