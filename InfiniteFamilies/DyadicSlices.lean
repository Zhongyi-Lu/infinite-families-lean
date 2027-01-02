import InfiniteFamilies.DyadicPeaks

namespace InfiniteFamilies.Coordinate
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Crossing
open Density
variable {F : Set (Finset ℕ)} {w : ℕ → ℝ} {A : Set ℕ}

def mesh (i : ℕ) := (i+1)*(i+2)

theorem mesh_sum (s : Finset ℕ) : ∑ i ∈ s, 1 / (mesh i : ℝ) ≤ 1 := by
  let n := s.sup id + 1
  have sub : s ⊆ range n := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
  let f (i : ℕ) := 1 / ((i:ℝ)+1)
  have e (i : ℕ) (_ : i ∈ range n) : 1 / (mesh i : ℝ) = f i - f (i+1) := by
    unfold f mesh
    push_cast
    rw [show (i:ℝ)+1+1 = i+2 by ring]
    field_simp
    ring
  rw [sum_congr rfl e,sum_range_sub']
  exact (sub_le_self _ (by unfold f; positivity)).trans (by simp [f])

private theorem available (n j : ℕ) :
    ∃ p ⊆ dyadic j, p.card = 2^(j-n) :=
  exists_subset_card_eq (by rw [dyadic_card]; exact Nat.pow_le_pow_right (by decide) (Nat.sub_le j n))

def slice (n j : ℕ) : Finset ℕ := (available n j).choose

theorem slice_sub (n j : ℕ) : slice n j ⊆ dyadic j :=
  (available n j).choose_spec.1

theorem slice_share {n j : ℕ} (h : n ≤ j) :
    ((slice n j).card:ℝ) / 2^j = 1 / (2:ℝ)^n := by
  rw [slice,(available n j).choose_spec.2]
  push_cast
  rw [div_eq_div_iff (by positivity) (by positivity),← pow_add,Nat.sub_add_cancel h,one_mul]

end Crossing

end
end InfiniteFamilies.Coordinate
