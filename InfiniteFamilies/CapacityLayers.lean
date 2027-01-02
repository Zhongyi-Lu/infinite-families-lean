import InfiniteFamilies.BlockEstimates

/-! Integer decomposition for uniform capacities by peeling off one layer. -/
namespace InfiniteFamilies.Coordinate.Boundary
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {F : Set (Finset ℕ)} {hf : FullCover F} {s t : Finset ℕ} {i j n : ℕ}

variable {q r : ℕ} {u : ℕ → ℕ}

theorem peel (c : ∀ i ∈ s, u i ≤ q+1) (b : ∑ i ∈ s, u i ≤ (q+1)*r) :
    ∃ t ⊆ s, t.card ≤ r ∧ (∀ i ∈ t, 0 < u i) ∧
      (∀ i ∈ s, u i - (if i ∈ t then 1 else 0) ≤ q) ∧
      ∑ i ∈ s, (u i - (if i ∈ t then 1 else 0)) ≤ q*r := by
  let full := s.filter (fun i => q+1 ≤ u i)
  let live := s.filter (fun i => 0 < u i)
  have sub : full ⊆ live := by
    intro i hi
    obtain ⟨a,h⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨a,by omega⟩
  have le : full.card ≤ r := by
    have d : ∑ _i ∈ full, (q+1) ≤ (q+1)*r :=
      (sum_le_sum fun i hi => (mem_filter.mp hi).2).trans
        ((sum_le_sum_of_subset (show full ⊆ s from filter_subset _ _)).trans b)
    rw [sum_const,smul_eq_mul,mul_comm] at d
    exact Nat.le_of_mul_le_mul_left d (by omega)
  obtain ⟨t,a,h,e⟩ := exists_subsuperset_card_eq sub
    (le_min le (card_le_card sub)) (min_le_right r live.card)
  have d : t ⊆ s := h.trans (filter_subset _ _)
  have p : ∀ i ∈ t, 0 < u i := fun i hi => (mem_filter.mp (h hi)).2
  have c' (i) (hi : i ∈ s) : u i - (if i ∈ t then 1 else 0) ≤ q := by
    have := c i hi
    by_cases k : i ∈ t
    · simp [k]; omega
    have lt : ¬ q+1 ≤ u i := fun u => k (a (mem_filter.mpr ⟨hi,u⟩))
    simp [k]; omega
  refine ⟨t,d,e.le.trans (min_le_left _ _),p,c',?_⟩
  by_cases z : r ≤ live.card
  · rw [min_eq_left z] at e
    have eq : (∑ i ∈ s, (u i - (if i ∈ t then 1 else 0))) + r = ∑ i ∈ s, u i := by
      have one : (∑ i ∈ s, if i ∈ t then 1 else 0 : ℕ) = r := by
        rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr d,sum_const,smul_eq_mul,mul_one,e]
      rw [← one,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      apply Nat.sub_add_cancel
      split
      · exact p i ‹_›
      exact Nat.zero_le _
    rw [Nat.succ_mul] at b
    omega
  · have eq : ∑ i ∈ live, (u i - (if i ∈ t then 1 else 0)) =
        ∑ i ∈ s, (u i - (if i ∈ t then 1 else 0)) := by
      refine sum_subset (filter_subset _ _) fun i hi ni => ?_
      have : ¬ 0 < u i := fun l => ni (mem_filter.mpr ⟨hi,l⟩)
      omega
    rw [← eq]
    exact (sum_le_sum (fun i hi => c' i (mem_filter.mp hi).1)).trans (by
      rw [sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_left _ (le_of_not_ge z))

theorem distribute (c : ∀ i ∈ s, u i ≤ q) (b : ∑ i ∈ s, u i ≤ q*r) :
    ∃ A : ℕ → Finset ℕ, (∀ k < q, A k ⊆ s ∧ (A k).card ≤ r) ∧
      ∀ i ∈ s, ∑ k ∈ range q, (if i ∈ A k then 1 else 0 : ℕ) = u i := by
  induction q generalizing u with
  | zero => exact ⟨fun _ => ∅,by simp,fun i hi => by simpa using (Nat.eq_zero_of_le_zero (c i hi)).symm⟩
  | succ q ih =>
    obtain ⟨t,d,l,p,c',b'⟩ := peel c b
    obtain ⟨A,h,e⟩ := ih c' b'
    let B := fun k => if k = q then t else A k
    refine ⟨B,?_,?_⟩
    · intro k hk
      by_cases z : k = q
      · simpa [B,z] using And.intro d l
      simpa [B,z] using h k (by omega)
    intro i hi
    rw [sum_range_succ]
    have g : ∑ k ∈ range q, (if i ∈ B k then 1 else 0 : ℕ) =
        u i - (if i ∈ t then 1 else 0) := by
      rw [← e i hi]
      exact sum_congr rfl fun k hk => by simp [B,(mem_range.mp hk).ne]
    rw [g,show B q = t by simp [B]]
    apply Nat.sub_add_cancel
    split
    · exact p i ‹_›
    exact Nat.zero_le _

end
end InfiniteFamilies.Coordinate.Boundary
