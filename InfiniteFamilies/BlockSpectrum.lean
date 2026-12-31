import InfiniteFamilies.BlockCore
import InfiniteFamilies.BlockLift
import InfiniteFamilies.BlockThreshold
import InfiniteFamilies.Transversal
import InfiniteFamilies.Width

/-!
With the intersection spectrum fixed to all multiples of a positive integer `d`,
the minimum positive width can still follow any nondecreasing sequence of positive integers.
The same realization also specifies every finite deletion individually.
-/

namespace InfiniteFamilies

open Topology

private theorem half_clopen : IsClopen {x : Branch | x 0 = false} :=
  (isClopen_discrete {false}).preimage (continuous_apply 0)

/-- Short certificates elsewhere can always be chosen as singletons.
Thus any finite transversal obstruction already occurs at z. -/
theorem positiveCover_iff_center {F : Branch → Set ℕ} {z : Branch} (hz : z 0 = false)
    (hc : Continuous (code F))
    (hex : ∀ x, x ≠ z → ∀ D : Finset ℕ, ∃ i ∈ F x, i ∉ D ∧ ∀ y, i ∈ F y → x 0 = y 0)
    (D : Finset ℕ) (k : ℕ) :
    PositiveCover F {x | x 0 = false} D k ↔
      ¬ Hits (certificateEdges F {x | x 0 = false} z k) D := by
  constructor
  · exact fun h => (positiveCover_iff_no_transversal hc half_clopen).mp h z hz
  · intro h
    obtain ⟨t, ht, hd, hsub, hcert⟩ := not_hits_minimalEdges_iff.mp h
    apply (positiveCover_iff hc half_clopen).mpr
    intro x hx
    by_cases he : x = z
    · subst x
      exact ⟨t, ht, hd, hsub, hcert⟩
    have hn : t.Nonempty := by
      apply Finset.ne_empty_iff_nonempty.mp
      intro hem
      have hf : true = false := hcert (fun _ => true) (by simp [hem])
      contradiction
    obtain ⟨i, hi, hiD, hside⟩ := hex x he D
    have hk := (Finset.one_le_card.mpr hn).trans ht
    refine ⟨{i}, by simpa using hk, Finset.disjoint_singleton_left.mpr hiD,
      ?_, fun y hy => (hside y (hy (Finset.mem_singleton_self _))).symm.trans hx⟩
    simpa only [Finset.coe_singleton, Set.singleton_subset_iff] using hi

/-- The point z and its enumeration e are fixed before D, r or k is chosen.
A deletion blocks all length-≤k certificates at z precisely if it deletes
every distinguished label whose index i has w(i) ≤ k. -/
theorem block_width_profile_iff {d : ℕ} (hd : 0 < d) (w : ℕ → ℕ) :
    (Monotone w ∧ ∀ r, 0 < w r) ↔
    ∃ (F : Branch → Set ℕ) (z : Branch) (e : ℕ ↪ ℕ),
      IsFamily Set.univ F ∧ IsClosedEmbedding (code F) ∧
      spectrum F = Set.range (fun n : ℕ => d * n) ∧ z 0 = false ∧ F z = Set.range e ∧
      (∀ D k, Hits (certificateEdges F {x | x 0 = false} z k) D ↔
        ∀ i, w i ≤ k → e i ∈ D) ∧
      (∀ D k, PositiveCover F {x | x 0 = false} D k ↔ ∃ i, e i ∉ D ∧ w i ≤ k) ∧
      ∀ r k, RobustWidth F {x | x 0 = false} r k ↔ w r ≤ k := by
  constructor
  · rintro ⟨hw, hp⟩
    let g := fun i => w i - 1
    have hg : Monotone g := fun _ _ h => Nat.sub_le_sub_right (hw h) 1
    have shift (i k : ℕ) : g i < k ↔ w i ≤ k := by
      rw [← Nat.succ_le_iff, Nat.succ_eq_add_one]
      unfold g
      rw [Nat.sub_add_cancel (hp i)]
    obtain ⟨T, hc, hf, he, _, hr⟩ := exists_blockTrace hd g
    obtain ⟨C, a, z, hz, htest, hcen, htr, hpair, hall⟩ := exists_block_core hd T hc hf he
    obtain ⟨F, e, fam, emb, spec, hF, _, extra, hcv⟩ :=
      lift_block_core hd T C a z hz htest hcen htr hpair hall
    have per (D : Finset ℕ) (k : ℕ) :
        PositiveCover F {x | x 0 = false} D k ↔ ∃ i, e i ∉ D ∧ w i ≤ k := by
      rw [hcv, block_deletion_threshold hd hg T hr e]
      simp only [shift]
    refine ⟨F, z, e, fam, emb, spec, hz, hF, ?_, per, ?_⟩
    · intro D k
      have eq := (positiveCover_iff_center hz emb.continuous extra D k).symm.trans (per D k)
      constructor
      · intro h i hi
        by_contra hD
        exact eq.mpr ⟨i, hD, hi⟩ h
      · intro h
        by_contra hn
        obtain ⟨i, hD, hi⟩ := eq.mp hn
        exact hD (h i hi)
    · intro r k
      simp only [RobustWidth, hcv]
      exact (block_width_threshold hd hg T hr e r k).trans (shift r k)
  · rintro ⟨F, z, _, fam, emb, _, hz, _, _, _, hw⟩
    have hproper : {x : Branch | x 0 = false} ≠ Set.univ := by
      intro h
      have hf : true = false := Set.eq_univ_iff_forall.mp h (fun _ => true)
      contradiction
    obtain ⟨v, hv, he⟩ :=
      fam.exists_optimal_width emb.continuous half_clopen ⟨z, hz⟩ hproper
    have eq : w = v := funext fun r => le_antisymm
      ((hw r _).mp ((he r _).mpr le_rfl)) ((he r _).mp ((hw r _).mpr le_rfl))
    exact eq.symm ▸ hv

end InfiniteFamilies
