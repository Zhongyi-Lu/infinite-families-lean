import InfiniteFamilies.DensityBlocks

namespace InfiniteFamilies.Coordinate.Density
open Finset
open scoped Classical
noncomputable section

variable {D : ℕ → Finset ℕ} {W : ℕ → Set (ℕ → ℝ)} {A : Set ℕ}

theorem no_copy (hd : Apart D) (small : Small D W A) : ¬ ContainsC0 (tests D W) A := by
  intro h
  obtain ⟨M⟩ := TestMatrix.of_copy (full hd W) h
  have grow (k : ℕ) : ∃ t ∈ tests D W, ∃ n : ℕ,
      (k:ℝ)*M.r ≤ ∑ j ∈ range n, mass (t ∩ M.s j) (M.w j) := by
    induction k with
    | zero =>
      exact ⟨∅,(full hd W).2 _ ((full hd W).1 0) _ (empty_subset _),0,by simp⟩
    | succ k ih =>
      obtain ⟨s,hs,n,le⟩ := ih
      obtain ⟨K,ok⟩ := join_late hd small hs
      let l := max K n
      have late : ∀ x ∈ M.s l, K ≤ x :=
        fun x hx => (le_max_left _ _).trans (M.escape l x hx)
      refine ⟨_,ok _ (M.face l) (M.sub l) late,l+1,?_⟩
      rw [sum_range_succ,union_inter_distrib_right,inter_self,
        union_eq_right.mpr inter_subset_right,Nat.cast_succ,add_mul,one_mul]
      refine add_le_add (le.trans ?_) (M.big l).le
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono (le_max_right K n))
        (fun _ _ _ => mass_nonneg _ _))
      exact sum_le_sum fun _ _ => mass_mono _ (inter_subset_inter_right subset_union_left)
  obtain ⟨k,gt⟩ := exists_nat_gt (M.C/M.r)
  obtain ⟨t,ht,n,le⟩ := grow k
  exact ((div_lt_iff₀ M.low).mp gt).not_ge (le.trans (M.bound _ ht n))

end
end InfiniteFamilies.Coordinate.Density
