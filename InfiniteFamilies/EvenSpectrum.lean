import InfiniteFamilies.BlockSpectrum
import InfiniteFamilies.EvenCore
import InfiniteFamilies.EvenLift
import InfiniteFamilies.EvenWidth
import InfiniteFamilies.Transversal
import InfiniteFamilies.Width

/-!
With the intersection spectrum fixed to all even sizes, the minimum positive
width can still follow any nondecreasing sequence of positive integers.
The same realization also specifies every finite deletion individually.
-/

namespace InfiniteFamilies

open Topology

/-- The point z and its enumeration e are fixed before D, r or k is chosen.
A deletion blocks all length-≤k certificates at z precisely if it deletes
every distinguished label whose index i has w(i) ≤ k. -/
theorem even_width_profile_iff (w : ℕ → ℕ) :
    (Monotone w ∧ ∀ r, 0 < w r) ↔
    ∃ (F : Branch → Set ℕ) (z : Branch) (e : ℕ ↪ ℕ),
      IsFamily Set.univ F ∧ IsClosedEmbedding (code F) ∧
      spectrum F = Set.range (fun n : ℕ => 2*n) ∧ z 0 = false ∧ F z = Set.range e ∧
      (∀ D k, Hits (certificateEdges F {x | x 0 = false} z k) D ↔
        ∀ i, w i ≤ k → e i ∈ D) ∧
      (∀ D k, PositiveCover F {x | x 0 = false} D k ↔ ∃ i, e i ∉ D ∧ w i ≤ k) ∧
      ∀ r k, RobustWidth F {x | x 0 = false} r k ↔ w r ≤ k :=
  block_width_profile_iff (d := 2) (by decide) w

/-- A single specified deletion forces width two, while without it width one
suffices. Width two always suffices, regardless of further finite bans. -/
theorem even_first_jump :
    ∃ (F : Branch → Set ℕ) (i : ℕ),
      IsFamily Set.univ F ∧ IsClosedEmbedding (code F) ∧
      spectrum F = Set.range (fun n : ℕ => 2*n) ∧
      ∀ D k, PositiveCover F {x | x 0 = false} D k ↔ (if i ∈ D then 2 else 1) ≤ k := by
  let w : ℕ → ℕ := fun r => if r = 0 then 1 else 2
  have hw : Monotone w := by intro i j hij; unfold w; split_ifs <;> omega
  have hp : ∀ i, 0 < w i := by intro i; unfold w; split <;> decide
  obtain ⟨F, _, e, hf, hc, hs, _, _, _, hd, _⟩ := (even_width_profile_iff w).mp ⟨hw, hp⟩
  refine ⟨F, e 0, hf, hc, hs, fun D k => ?_⟩
  rw [hd]
  by_cases h : e 0 ∈ D
  · rw [ite_eq_left h]
    constructor
    · rintro ⟨i, hi, hwk⟩
      have hne : i ≠ 0 := fun he => hi (he.symm ▸ h)
      simpa [w, hne] using hwk
    · intro hk
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ :=
        (Set.infinite_range_of_injective e.injective).exists_notMem_finset D
      exact ⟨i, hi, le_trans (show w i ≤ 2 from by unfold w; split <;> decide) hk⟩
  · rw [ite_eq_right h]
    exact ⟨fun ⟨i, _, hi⟩ => (hp i).trans_le hi, fun hk => ⟨0, h, hk⟩⟩

end InfiniteFamilies
