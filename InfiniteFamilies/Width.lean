import InfiniteFamilies.Bounds
import InfiniteFamilies.Representation
import InfiniteFamilies.Trace

/-! Classification of the optimal positive width as the deletion budget varies. -/

namespace InfiniteFamilies

open Topology

/-- For any r deletions, some index among 0,...,r survives. Include that index
and fill out the rest of the certificate with arbitrary surviving labels. -/
private theorem available_test (e : ℕ ↪ ℕ) (D : Finset ℕ) {r : ℕ} (hr : D.card ≤ r) (m : ℕ) :
    ∃ t : Finset ℕ, t.card = m + 1 ∧ (∀ i ∈ t, e i ∉ D) ∧ ∃ i ∈ t, i ≤ r := by
  have hlt : D.card < ((Finset.range (r+1)).image e).card := by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_range]
    exact Nat.lt_succ_of_le hr
  obtain ⟨_, hj, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  have hfin := (D.finite_toSet.preimage e.injective.injOn).insert i
  obtain ⟨s, hs, hcard⟩ := (Set.infinite_univ.sdiff hfin).exists_subset_card_eq m
  have hni : i ∉ s := fun h => (hs h).2 (Set.mem_insert _ _)
  refine ⟨insert i s, by rw [Finset.card_insert_of_notMem hni, hcard], ?_,
    i, Finset.mem_insert_self _ _, Nat.le_of_lt_succ (Finset.mem_range.mp hi)⟩
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl | h
  · exact hd
  · exact fun hm => (hs h).2 (Set.mem_insert_of_mem _ hm)

/-- The optimum for the capacity family is exact. For the lower bound ban the
first r distinguished labels. All remaining tests of size ≤ g(r) can be imitated. -/
theorem realize_width_profile {g : ℕ → ℕ} (hg : Monotone g) :
    ∃ (F : Branch → Set ℕ) (U : Set Branch),
      IsFamily Set.univ F ∧ IsClosedEmbedding (code F) ∧
      IsClopen U ∧ U.Nonempty ∧ U ≠ Set.univ ∧
      U = {b | b 0 = false} ∧ spectrum F = Set.univ ∧
      ∀ r k, RobustWidth F U r k ↔ g r < k := by
  obtain ⟨F, U, x, e, hf, hc, hu, hx, hp, _, hleft, hspec, _, hcover⟩ :=
    (trace_realization_iff _).mp (capacityFamily_properties g)
  refine ⟨F, U, hf, hc, hu, ⟨x, hx⟩, hp, hleft, hspec, fun r k => ⟨?_, ?_⟩⟩
  · intro hw
    let D := (Finset.range r).image e
    have hd : D.card ≤ r := by
      unfold D
      rw [Finset.card_image_of_injective _ e.injective, Finset.card_range]
    obtain ⟨t, ht, havoid, hbad⟩ := (hcover D k).mp (hw D hd)
    apply lt_of_not_ge
    intro hk
    apply hbad
    apply (capacityFamily_finset g t).mpr
    intro i hi
    have hri : r ≤ i := le_of_not_gt fun hil =>
      havoid i hi (Finset.mem_image_of_mem e (Finset.mem_range.mpr hil))
    exact ht.trans (hk.trans (hg hri))
  · intro hk D hd
    obtain ⟨t, ht, havoid, i, hi, hir⟩ := available_test e D hd (g r)
    apply (hcover D k).mpr
    refine ⟨t, ht ▸ hk, havoid, fun hb => ?_⟩
    have hle := ((capacityFamily_finset g t).mp hb i hi).trans (hg hir)
    exact Nat.not_succ_le_self _ (ht ▸ hle)

/-- The optimal width is finite and nondecreasing for every nontrivial clopen
in every continuous almost disjoint family, irrespective of the spectrum. -/
theorem IsFamily.exists_optimal_width {A : Set ℕ} {F : Branch → Set ℕ} {U : Set Branch}
    (hf : IsFamily A F) (hc : Continuous (code F)) (hu : IsClopen U)
    (hn : U.Nonempty) (hp : U ≠ Set.univ) :
    ∃ w : ℕ → ℕ, (Monotone w ∧ ∀ r, 0 < w r) ∧
      ∀ r k, RobustWidth F U r k ↔ w r ≤ k := by
  obtain ⟨g, hg, h⟩ := exists_width_profile (hf.positiveCover hc hu) hn hp
  exact ⟨fun r => g r + 1, ⟨fun _ _ hle => Nat.succ_le_succ (hg hle), fun _ => Nat.succ_pos _⟩, h⟩

/-- All and only nondecreasing, strictly positive integer sequences occur.
Even the target half-space and the full intersection spectrum can be fixed in advance. -/
theorem width_profile_iff (w : ℕ → ℕ) :
    (Monotone w ∧ ∀ r, 0 < w r) ↔
    ∃ (F : Branch → Set ℕ) (U : Set Branch),
      IsFamily Set.univ F ∧ IsClosedEmbedding (code F) ∧
      IsClopen U ∧ U.Nonempty ∧ U ≠ Set.univ ∧
      U = {b | b 0 = false} ∧ spectrum F = Set.univ ∧
      ∀ r k, RobustWidth F U r k ↔ w r ≤ k := by
  constructor
  · rintro ⟨hw, hp⟩
    have hg : Monotone (fun r => w r - 1) := fun _ _ h => Nat.sub_le_sub_right (hw h) 1
    obtain ⟨F, U, hf, hc, hu, hn, hpr, hl, hs, eq⟩ := realize_width_profile hg
    refine ⟨F, U, hf, hc, hu, hn, hpr, hl, hs, fun r k => ?_⟩
    rw [eq, ← Nat.succ_le_iff, Nat.succ_eq_add_one, Nat.sub_add_cancel (hp r)]
  · rintro ⟨F, U, hf, hc, hu, hn, hpr, _, _, eq⟩
    obtain ⟨g, hgood, h⟩ := hf.exists_optimal_width hc.continuous hu hn hpr
    have he : w = g := funext fun r =>
      le_antisymm ((eq r _).mp ((h r _).mpr le_rfl))
        ((h _ _).mp ((eq _ _).mpr le_rfl))
    exact he.symm ▸ hgood

end InfiniteFamilies
