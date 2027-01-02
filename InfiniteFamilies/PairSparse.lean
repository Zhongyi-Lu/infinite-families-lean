import InfiniteFamilies.PairAttainment

/-! Spare coordinates obstruct attainment at the threshold, even in the interior. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

def Spare (S : Model) : Prop :=
  ∀ n, 0 < n → ∀ i ∈ S.P.D n, ∃ j ∈ S.P.D n, j ≠ i ∧ ({i,j} : Finset ℕ) ∈ S.F

theorem other_coordinate (u : Spare S) (l : 0 < n) (d : i ∈ S.P.D n)
    {g : Y S} (e : g ∈ extremes S.cover) :
    ∃ j ∈ S.P.D n, j ≠ i ∧ |cf g j| = 1 := by
  obtain ⟨v,⟨w,b,_,z,h⟩,a⟩ := extreme_vertex S.independent e n
  by_cases m : ∃ j ∈ w, j ≠ i
  · obtain ⟨j,p,q⟩ := m
    exact ⟨j,b p,q,by rw [a j (b p),h j,ite_eq_left p]⟩
  obtain ⟨j,p,q,c⟩ := u n l i d
  have r : w ⊆ ({i,j} : Finset ℕ) := by
    intro k hk
    have v : k = i := by_contra fun t => m ⟨k,hk,t⟩
    simp [v]
  have y := z {i,j} (insert_subset d (singleton_subset_iff.mpr p)) c r
  exact (m ⟨j,by rw [← y]; simp,q⟩).elim

theorem chosen_coordinate {f : Y S} (e : f ∈ extremes S.cover) (n : ℕ) :
    ∃ i ∈ S.P.D n, |cf f i| = 1 := by
  obtain ⟨v,⟨w,b,_,z,h⟩,a⟩ := extreme_vertex S.independent e n
  obtain ⟨j,p⟩ := S.live n
  have d : w.Nonempty := by
    by_contra! m
    have g := z {j} (singleton_subset_iff.mpr p) (S.cover.1 j) (by simp [m])
    simp [m] at g
  obtain ⟨i,t⟩ := d
  exact ⟨i,b t,by rw [a i (b t),h i,ite_eq_left t]⟩

def single (S : Model) (i : ℕ) (f : Y S) := mask S.cover {i} f

theorem single_norm {f : Y S} (e : f ∈ extremes S.cover) (d : |cf f i| = 1) :
    ‖single S i f‖ = 1 := by
  refine le_antisymm ((mask_le _ _).trans (by simpa [Metric.mem_closedBall] using e.1)) ?_
  simpa [single,cf_mask,cut,d] using cf_le (single S i f) i

theorem part_single (f : Y S) (d : i ∈ S.P.D n) :
    part S n (single S i f) = single S i f := by
  refine cf_ext fun j => ?_
  by_cases v : j = i
  · subst j
    simp [part,single,cf_mask,cut,d]
  simp [part,single,cf_mask,cut,v]

theorem sparse_lower (u : Spare S) (l : 0 < n) (d : i ∈ S.P.D n)
    {g : Y S} (e : g ∈ extremes S.cover) (f : Y S) (a : ℝ) (p : 0 ≤ b) :
    b ≤ ‖a • single S i f - b • part S n g‖ := by
  obtain ⟨j,m,h,w⟩ := other_coordinate u l d e
  have c := cf_le (a • single S i f - b • part S n g) j
  change |a * cf (single S i f) j - b * cf (part S n g) j| ≤ _ at c
  rw [part_agree n g j m] at c
  simpa only [single,cf_mask,cut,Finset.mem_singleton,ite_eq_right h,mul_zero,zero_sub,
    abs_neg,abs_mul,abs_of_nonneg p,w,mul_one] using c

theorem sparse_upper {f : Y S} (e : f ∈ extremes S.cover)
    (d : i ∈ S.P.D n) (p : 0 ≤ a) (q : a ≤ b) :
    ‖a • single S i f - b • part S n f‖ ≤ b := by
  let g := mask S.cover (S.P.D n \ {i}) f
  have v : part S n f = single S i f + g := by
    apply cf_ext
    intro j
    change cf (part S n f) j = cf (single S i f) j + cf g j
    by_cases r : j = i
    · subst j
      simp [part,single,g,cf_mask,cut,d]
    simp [part,single,g,cf_mask,cut,r]
  have c : ‖g‖ ≤ 1 := (mask_le _ _).trans (by simpa [Metric.mem_closedBall] using e.1)
  rw [norm_sub_rev,show b • part S n f - a • single S i f =
    (b-a) • part S n f + a • g by rw [v]; module]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg p,
    abs_of_nonneg (sub_nonneg.mpr q),component_one e]
  linarith [mul_le_of_le_one_right p c]

end
end InfiniteFamilies.Coordinate.OrderedPairs
