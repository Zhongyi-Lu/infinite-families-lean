import InfiniteFamilies.BlockTrace
import Mathlib.Data.Nat.Find

/-! Exact deletion thresholds for the positive tests on traces of length-d blocks. -/

namespace InfiniteFamilies

/-- With the offset aligned to the least available index, every short test can
be imitated. In the converse direction, spacing the labels d apart forces any
imitating trace to use at least one block per label, regardless of its offset. -/
theorem block_deletion_threshold {d : ℕ} (hd : 0 < d) {g : ℕ → ℕ} (hg : Monotone g)
    (T : Branch → Set ℕ)
    (hr : ∀ s : Set ℕ, s ∈ Set.range T ↔ ∃ p : ℕ, p < d ∧
      ∃ S ∈ capacityFamily (fun j => g (p + d * j)), s = blockTrace d p S)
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
    let p := r % d
    let q (i : ℕ) := (i - p) / d
    have least (i : ℕ) (hi : i ∈ t) : r ≤ i := Nat.find_min' hex (havoid i hi)
    have base : p + d * q r = r := by
      have split : r - p = d * (r / d) := Nat.sub_eq_of_eq_add' (Nat.mod_add_div r d).symm
      unfold q
      rw [split, Nat.mul_div_cancel_left _ hd]
      exact Nat.mod_add_div r d
    have hcap : (↑(t.image q) : Set ℕ) ∈ capacityFamily (fun j => g (p + d * j)) := by
      apply (capacityFamily_finset _ _).mpr
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      have hqi : q r ≤ q i := Nat.div_le_div_right (Nat.sub_le_sub_right (least i hi) p)
      have hle := base.ge.trans (Nat.add_le_add_left (Nat.mul_le_mul_left d hqi) p)
      exact Finset.card_image_le.trans (ht.trans (hk.trans (hg hle)))
    obtain ⟨b, hb⟩ := (hr _).mpr ⟨p, Nat.mod_lt r hd, ↑(t.image q), hcap, rfl⟩
    apply hbad b
    rw [hb]
    exact fun i hi => ⟨(Nat.mod_le r d).trans (least i hi), Finset.mem_image_of_mem q hi⟩
  · rintro ⟨i, hi, hk⟩
    let a (j : ℕ) := i + d * j
    have ha : Function.Injective a := fun _ _ h => Nat.mul_left_cancel hd (Nat.add_left_cancel h)
    have hfin := (D.finite_toSet.preimage (e.injective.comp ha).injOn).insert 0
    obtain ⟨s, hs, hcard⟩ := (Set.infinite_univ.sdiff hfin).exists_subset_card_eq (g i)
    let u := insert 0 s
    have hzero : 0 ∈ u := Finset.mem_insert_self _ _
    have hu : u.card = g i + 1 := by
      have hn : 0 ∉ s := fun h => (hs h).2 (Set.mem_insert _ _)
      exact (Finset.card_insert_of_notMem hn).trans (congrArg Nat.succ hcard)
    refine ⟨u.image a, ?_, ?_, fun b hb => ?_⟩
    · rw [Finset.card_image_of_injective _ ha, hu]
      exact hk
    · intro j hj
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hj
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact hi
      · exact fun hm => (hs hl).2 (Set.mem_insert_of_mem _ hm)
    · obtain ⟨p, _, S, hS, he⟩ := (hr (T b)).mp (Set.mem_range_self b)
      rw [he] at hb
      have hpi : p ≤ i := (hb (Finset.mem_image_of_mem a hzero)).1
      let q (j : ℕ) := (i - p) / d + j
      have hsub : (↑(u.image q) : Set ℕ) ⊆ S := by
        intro j hj
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hj
        have h := (hb (Finset.mem_image_of_mem a hl)).2
        unfold a at h
        rwa [Nat.sub_add_comm hpi, Nat.add_mul_div_left _ _ hd] at h
      have hle : p + d * q 0 ≤ i := (Nat.le_sub_iff_add_le' hpi).mp (Nat.mul_div_le _ _)
      have bound := (hS (u.image q) hsub (q 0) (Finset.mem_image_of_mem q hzero)).trans (hg hle)
      have hq : Function.Injective q := fun _ _ h => Nat.add_left_cancel h
      rw [Finset.card_image_of_injective _ hq, hu] at bound
      exact Nat.not_succ_le_self _ bound

/-- Erasing the first r distinguished labels realizes the worst deletion of size at most r. -/
theorem block_width_threshold {d : ℕ} (hd : 0 < d) {g : ℕ → ℕ} (hg : Monotone g)
    (T : Branch → Set ℕ)
    (hr : ∀ s : Set ℕ, s ∈ Set.range T ↔ ∃ p : ℕ, p < d ∧
      ∃ S ∈ capacityFamily (fun j => g (p + d * j)), s = blockTrace d p S)
    (e : ℕ ↪ ℕ) (r k : ℕ) :
    (∀ D : Finset ℕ, D.card ≤ r → ∃ t : Finset ℕ, t.card ≤ k ∧
      (∀ i ∈ t, e i ∉ D) ∧ ∀ b, ¬ (t : Set ℕ) ⊆ T b) ↔ g r < k := by
  simp only [block_deletion_threshold hd hg T hr e]
  constructor
  · intro h
    obtain ⟨i, hi, hk⟩ := h ((Finset.range r).image e)
      (by rw [Finset.card_image_of_injective _ e.injective, Finset.card_range])
    have hri : r ≤ i := le_of_not_gt fun hil =>
      hi (Finset.mem_image_of_mem e (Finset.mem_range.mpr hil))
    exact lt_of_le_of_lt (hg hri) hk
  · intro hk D hd'
    have hlt : D.card < ((Finset.range (r + 1)).image e).card := by
      rw [Finset.card_image_of_injective _ e.injective, Finset.card_range]
      exact Nat.lt_succ_of_le hd'
    obtain ⟨_, hj, hD⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact ⟨i, hD, lt_of_le_of_lt (hg (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) hk⟩

end InfiniteFamilies
