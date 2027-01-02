import InfiniteFamilies.StarAvoidance

/-! Count all hands on the remaining vertices. Deleting the center
injects the hands seen by any one face into the smaller binomial layer. -/
namespace InfiniteFamilies.Coordinate.StarBoundary
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {n i j : ℕ} {s t : Finset ℕ}

theorem count (t : Finset ℕ) (n j : ℕ) :
    ((t.powersetCard (n+1)).filter (j ∈ ·)).card ≤ (t.card-1).choose n := by
  by_cases h : j ∈ t
  · rw [← card_erase_of_mem h,← card_powersetCard]
    refine card_le_card_of_injOn (fun s => s.erase j) ?_ ?_
    · intro s hs
      obtain ⟨a,e⟩ := mem_filter.mp hs
      obtain ⟨p,c⟩ := mem_powersetCard.mp a
      exact mem_powersetCard.mpr ⟨erase_subset_erase _ p,by rw [card_erase_of_mem e,c]; omega⟩
    intro s hs u hu e
    have g := congrArg (insert j) e
    simpa only [insert_erase (mem_filter.mp hs).2,insert_erase (mem_filter.mp hu).2] using g
  have z : (t.powersetCard (n+1)).filter (j ∈ ·) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro s hs
    obtain ⟨a,e⟩ := mem_filter.mp hs
    exact h ((mem_powersetCard.mp a).1 e)
  simp [z]

theorem mass_units (s : Finset ℕ) (n : ℕ) (d : Finset (Finset ℕ)) :
    mass s (∑ t ∈ d, unit (code n t)).val ≤
      ∑ t ∈ d, mass s (unit (code n t)).val := by
  induction d using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty]
    exact le_of_eq (sum_eq_zero (s := s) (f := fun i => |(0 : X).val i|)
      fun i _ => (abs_zero : |(0:ℝ)| = 0))
  | @insert t d h ih =>
    rw [sum_insert h,sum_insert h,Space.val_add]
    exact (mass_add _ _ _).trans (add_le_add le_rfl ih)

def test (n : ℕ) (t : Finset ℕ) : X := ∑ s ∈ t.powersetCard (n+1), unit (code n s)

theorem test_norm (h : t ⊆ vertices n) :
    ‖test n t‖ ≤ ((t.card-1).choose n : ℝ) := by
  rw [Space.norm_le_iff]
  intro u hu
  obtain ⟨j,p⟩ := hu n
  apply (mass_units u n (t.powersetCard (n+1))).trans
  refine le_trans (b := ∑ s ∈ t.powersetCard (n+1), if j ∈ s then (1:ℝ) else 0) ?_ ?_
  · apply sum_le_sum
    intro s hs
    have a : s ∈ cards n := powersetCard_mono h hs
    simp only [mass,unit_val]
    simp_rw [apply_ite abs,abs_one,abs_zero]
    rw [sum_ite_eq _ _ (fun _ => (1:ℝ))]
    by_cases r : code n s ∈ u
    · have b := p _ r (level_code n s)
      rw [hand_code a] at b
      simp [r,b]
    simp [r]
    split <;> norm_num
  rw [sum_boole]
  exact_mod_cast count t n j

end
end InfiniteFamilies.Coordinate.StarBoundary
