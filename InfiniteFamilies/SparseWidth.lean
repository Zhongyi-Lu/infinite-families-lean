import InfiniteFamilies.SparseTraces
import InfiniteFamilies.WidthObstruction
import InfiniteFamilies.BlockSpectrum
import InfiniteFamilies.SpectrumCore
import InfiniteFamilies.SpectrumLift

/-!
For an arbitrary infinite exact spectrum S the full deletion law with a
complete enumeration is realizable iff either zero is allowed or the width
sequence is bounded, subject to positivity and monotonicity. If the sequence
is unbounded, the minimum number of omitted labels is exactly min S.
-/

namespace InfiniteFamilies

open Topology

/-- The labels omitted from the enumeration are still legal tests and may
still be deleted. The point, enumeration and model precede all deletions. -/
def IndexedWidth (S : Set ℕ) (w : ℕ → ℕ) (q : ℕ) : Prop :=
  ∃ (F : Branch → Set ℕ) (z : Branch) (e : ℕ ↪ ℕ),
    IsFamily Set.univ F ∧ IsClosedEmbedding (code F) ∧ spectrum F = S ∧
    z 0 = false ∧ Set.range e ⊆ F z ∧
    (F z \ Set.range e).Finite ∧ (F z \ Set.range e).ncard ≤ q ∧
    (∀ D k, Hits (certificateEdges F {x | x 0 = false} z k) D ↔
      ∀ i, w i ≤ k → e i ∈ D) ∧
    (∀ D k, PositiveCover F {x | x 0 = false} D k ↔ ∃ i, e i ∉ D ∧ w i ≤ k) ∧
    ∀ r k, RobustWidth F {x | x 0 = false} r k ↔ w r ≤ k

private theorem first_clopen : IsClopen {x : Branch | x 0 = false} :=
  (isClopen_discrete {false}).preimage (continuous_apply 0)

/-- Deleting the first r labels is worst possible for a monotone cost law. -/
theorem robustWidth_of_deletion_law {F : Branch → Set ℕ} {U : Set Branch}
    {e : ℕ ↪ ℕ} {w : ℕ → ℕ} (hw : Monotone w)
    (per : ∀ D k, PositiveCover F U D k ↔ ∃ i, e i ∉ D ∧ w i ≤ k) (r k : ℕ) :
    RobustWidth F U r k ↔ w r ≤ k := by
  constructor
  · intro h
    obtain ⟨i, hi, hk⟩ := (per _ _).mp (h ((Finset.range r).image e)
      (by rw [Finset.card_image_of_injective _ e.injective, Finset.card_range]))
    have hri : r ≤ i := le_of_not_gt fun hil =>
      hi (Finset.mem_image_of_mem e (Finset.mem_range.mpr hil))
    exact (hw hri).trans hk
  · intro hk D hd
    have hlt : D.card < ((Finset.range (r+1)).image e).card := by
      rw [Finset.card_image_of_injective _ e.injective, Finset.card_range]
      exact Nat.lt_succ_of_le hd
    obtain ⟨_, hj, hD⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact (per D k).mpr ⟨i, hD, (hw (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans hk⟩

private theorem necessary {S : Set ℕ} {w : ℕ → ℕ} {F : Branch → Set ℕ}
    {z : Branch} (hf : IsFamily Set.univ F) (hc : Continuous (code F))
    (hs : spectrum F = S) (hz : z 0 = false)
    (rob : ∀ r k, RobustWidth F {x | x 0 = false} r k ↔ w r ≤ k) :
    S.Infinite ∧ Monotone w ∧ ∀ i, 0 < w i := by
  have hi : (spectrum F).Infinite := hf.infinite_of_spectrum
    fun x y hne => ⟨x, y, hne, hf.finiteInter x y hne, rfl⟩
  have proper : {x : Branch | x 0 = false} ≠ Set.univ := by
    intro h
    have : true = false := Set.eq_univ_iff_forall.mp h (fun _ => true)
    contradiction
  obtain ⟨v, hv, he⟩ := hf.exists_optimal_width hc first_clopen ⟨z, hz⟩ proper
  have eq : w = v := funext fun r => le_antisymm
    ((rob r _).mp ((he r _).mpr le_rfl)) ((he r _).mp ((rob r _).mpr le_rfl))
  exact ⟨hs ▸ hi, eq.symm ▸ hv⟩

/-- The exact omission budget. Necessity of the last clause uses only the
per-deletion and budget laws, without the local transversal equivalence. -/
theorem indexedWidth_iff (S : Set ℕ) (w : ℕ → ℕ) (q : ℕ) :
    IndexedWidth S w q ↔
    S.Infinite ∧ Monotone w ∧ (∀ i, 0 < w i) ∧
      ((∃ n ∈ S, n ≤ q) ∨ ∃ M, ∀ i, w i ≤ M) := by
  constructor
  · rintro ⟨F, z, e, hf, hc, hs, hz, _, hfin, hq, _, per, rob⟩
    obtain ⟨hi, hw, hp⟩ := necessary hf hc.continuous hs hz rob
    refine ⟨hi, hw, hp, or_iff_not_imp_left.mpr fun hn => ?_⟩
    refine bounded_of_few_omissions hf hc.continuous first_clopen hz hfin ?_ per rob
    intro n hmem
    rw [hs] at hmem
    exact hq.trans_lt (lt_of_not_ge fun h => hn ⟨n, hmem, h⟩)
  · rintro ⟨hS, hw, hp, hq⟩
    let g := fun i => w i - 1
    have hg : Monotone g := fun _ _ h => Nat.sub_le_sub_right (hw h) 1
    have shift (i k : ℕ) : g i < k ↔ w i ≤ k := by
      rw [← Nat.succ_le_iff, Nat.succ_eq_add_one]
      unfold g
      rw [Nat.sub_add_cancel (hp i)]
    have allow : (∃ n ∈ S, n ≤ q) ∨ ∃ M, ∀ i, g i ≤ M :=
      hq.imp_right fun ⟨M, hM⟩ => ⟨M, fun i => (Nat.sub_le _ _).trans (hM i)⟩
    obtain ⟨T, a, ht, hfin, size, skip, cost⟩ := exists_profile_traces hS hg allow
    obtain ⟨C, c, z, hz, hC, hcen, htr, hpair, hcross, hall⟩ :=
      exists_sized_core hS T ht hfin size
    obtain ⟨F, E, hf, hc, hs, he, _, extra, cover⟩ :=
      lift_sized_core hS T C c z hz hC hcen htr hpair hcross hall
    let e := a.trans E
    have per (D : Finset ℕ) (k : ℕ) :
        PositiveCover F {x | x 0 = false} D k ↔ ∃ i, e i ∉ D ∧ w i ≤ k := by
      rw [cover, cost]
      simp only [shift, e]
    have diff : (F z \ Set.range e).Finite ∧ (F z \ Set.range e).ncard ≤ q := by
      rw [he]
      exact skip E
    refine ⟨F, z, e, hf, hc, hs, hz, ?_, diff.1, diff.2, ?_, per,
      robustWidth_of_deletion_law hw per⟩
    · rw [he]
      rintro _ ⟨i, rfl⟩
      exact ⟨a i, rfl⟩
    · intro D k
      have eq := (positiveCover_iff_center hz hc.continuous extra D k).symm.trans (per D k)
      constructor
      · intro h i hi
        by_contra hD
        exact eq.mpr ⟨i, hD, hi⟩ h
      · intro h
        by_contra hn
        obtain ⟨i, hD, hi⟩ := eq.mp hn
        exact hD (h i hi)

/-- Full signature: the enumeration covers every center label, so there
is an additional boundedness restriction precisely for spectra missing 0. -/
theorem spectrum_width_profile_iff (S : Set ℕ) (w : ℕ → ℕ) :
    (S.Infinite ∧ Monotone w ∧ (∀ i, 0 < w i) ∧ (0 ∈ S ∨ ∃ M, ∀ i, w i ≤ M)) ↔
    ∃ (F : Branch → Set ℕ) (z : Branch) (e : ℕ ↪ ℕ),
      IsFamily Set.univ F ∧ IsClosedEmbedding (code F) ∧
      spectrum F = S ∧ z 0 = false ∧ F z = Set.range e ∧
      (∀ D k, Hits (certificateEdges F {x | x 0 = false} z k) D ↔
        ∀ i, w i ≤ k → e i ∈ D) ∧
      (∀ D k, PositiveCover F {x | x 0 = false} D k ↔ ∃ i, e i ∉ D ∧ w i ≤ k) ∧
      ∀ r k, RobustWidth F {x | x 0 = false} r k ↔ w r ≤ k := by
  have h := indexedWidth_iff S w 0
  have zero : (∃ n ∈ S, n ≤ 0) ↔ 0 ∈ S := by simp
  rw [zero] at h
  rw [← h]
  constructor
  · rintro ⟨F, z, e, hf, hc, hs, hz, sub, fin, card, rest⟩
    have hle := Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero fin).mp (Nat.eq_zero_of_le_zero card))
    exact ⟨F, z, e, hf, hc, hs, hz, Set.Subset.antisymm hle sub, rest⟩
  · rintro ⟨F, z, e, hf, hc, hs, hz, he, rest⟩
    refine ⟨F, z, e, hf, hc, hs, hz, he.ge, ?_, ?_, rest⟩
    · rw [he, Set.sdiff_self]
      exact Set.finite_empty
    · rw [he, Set.sdiff_self, Set.ncard_empty]

/-- If w is unbounded, the optimal omission budget is attained and equals
the least allowed intersection size. -/
theorem least_omissions {S : Set ℕ} {w : ℕ → ℕ} {m : ℕ} (hS : S.Infinite)
    (hm : IsLeast S m) (hw : Monotone w) (hp : ∀ i, 0 < w i)
    (hu : ¬ ∃ M, ∀ i, w i ≤ M) :
    IsLeast {q | IndexedWidth S w q} m := by
  refine ⟨(indexedWidth_iff S w m).mpr ⟨hS, hw, hp, Or.inl ⟨m, hm.1, le_rfl⟩⟩, ?_⟩
  intro q hq
  obtain ⟨n, hn, hle⟩ := ((indexedWidth_iff S w q).mp hq).2.2.2.resolve_right hu
  exact (hm.2 hn).trans hle

/-- For the budget profile alone there is no zero/nonzero dichotomy. -/
theorem spectrum_robust_width_iff (S : Set ℕ) (w : ℕ → ℕ) :
    (S.Infinite ∧ Monotone w ∧ ∀ i, 0 < w i) ↔
    ∃ F : Branch → Set ℕ, IsFamily Set.univ F ∧ IsClosedEmbedding (code F) ∧
      spectrum F = S ∧ ∀ r k, RobustWidth F {x | x 0 = false} r k ↔ w r ≤ k := by
  constructor
  · rintro ⟨hS, hw, hp⟩
    obtain ⟨n, hn⟩ := hS.nonempty
    obtain ⟨F, _, _, hf, hc, hs, _, _, _, _, _, _, rob⟩ :=
      (indexedWidth_iff S w n).mpr ⟨hS, hw, hp, Or.inl ⟨n, hn, le_rfl⟩⟩
    exact ⟨F, hf, hc, hs, rob⟩
  · rintro ⟨F, hf, hc, hs, rob⟩
    exact necessary (z := fun _ => false) hf hc.continuous hs rfl rob

/-- The positive integer spectrum gives a concrete separation of the
full enumeration and budget-only laws for w(r) = r + 1. -/
theorem positive_spectrum_one_omission :
    IsLeast {q | IndexedWidth {n | 0 < n} (fun i => i+1) q} 1 := by
  apply least_omissions
  · exact (Set.infinite_range_of_injective Nat.succ_injective).mono
      (by rintro _ ⟨n, rfl⟩; exact Nat.succ_pos _)
  · exact ⟨Nat.zero_lt_one, fun _ h => h⟩
  · exact fun _ _ h => Nat.succ_le_succ h
  · exact fun i => Nat.succ_pos i
  · rintro ⟨M, hM⟩
    exact Nat.not_succ_le_self _ (hM M)

end InfiniteFamilies
