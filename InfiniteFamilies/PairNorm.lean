import InfiniteFamilies.PairModel

/-! The ordered two-block norm is between the old norm divided by one plus the maximal weight and the old norm. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

def cost (x : X S) (i j : ℕ) :=
  (‖block S i x‖ + weight S i * ‖block S j x‖) / (1 + weight S i)

theorem cost_le (x : X S) (i j) : cost x i j ≤ ‖view S x‖ := by
  rw [cost,div_le_iff₀ (by linarith [wp S i] : 0 < 1 + weight S i)]
  have a : ‖block S i x‖ ≤ ‖view S x‖ := part_le _ _
  have b : ‖block S j x‖ ≤ ‖view S x‖ := part_le _ _
  linarith [mul_le_mul_of_nonneg_left b (wp S i).le]

instance : Norm (X S) := ⟨fun x => sSup {r : ℝ | ∃ i j, i < j ∧ cost x i j = r}⟩

theorem cost_bound (x : X S) (h : i < j) : cost x i j ≤ ‖x‖ := by
  refine le_csSup (s := {r : ℝ | ∃ i j, i < j ∧ cost x i j = r})
    ⟨‖view S x‖,?_⟩ ⟨i,j,h,rfl⟩
  rintro _ ⟨k,l,_,rfl⟩
  exact cost_le _ _ _

theorem norm_iff (x : X S) (r : ℝ) : ‖x‖ ≤ r ↔ ∀ i j, i < j → cost x i j ≤ r := by
  refine ⟨fun h _ _ v => (cost_bound x v).trans h,fun h => ?_⟩
  refine csSup_le (s := {r : ℝ | ∃ i j, i < j ∧ cost x i j = r})
    ⟨_,0,1,by decide,rfl⟩ ?_
  rintro _ ⟨i,j,e,rfl⟩
  exact h _ _ e

theorem norm_pair (x : X S) (r : ℝ) : ‖x‖ ≤ r ↔ ∀ i j, i < j →
    ‖block S i x‖ + weight S i * ‖block S j x‖ ≤ r * (1 + weight S i) := by
  rw [norm_iff]
  exact forall_congr' fun i => forall_congr' fun _ => imp_congr_right fun _ =>
    div_le_iff₀ (add_pos zero_lt_one (wp S i))

theorem norm_view (x : X S) : ‖x‖ ≤ ‖view S x‖ :=
  (norm_iff x _).mpr fun i j _ => cost_le x i j

theorem first_bound (x : X S) (i : ℕ) :
    ‖block S i x‖ ≤ ‖x‖ * (1 + weight S i) :=
  (le_add_of_nonneg_right (mul_nonneg (wp S i).le (norm_nonneg _))).trans
    ((norm_pair x _).mp le_rfl _ _ (Nat.lt_succ_self i))

theorem cost_smul (a : ℝ) (x : X S) (i j : ℕ) :
    cost (a • x) i j = ‖a‖ * cost x i j := by
  simp only [cost,map_smul,norm_smul]
  ring

private theorem positive (x : X S) : 0 ≤ ‖x‖ := by
  refine le_trans ?_ (cost_bound x (show 0 < 1 by decide))
  have h := wp S 0
  unfold cost
  positivity

private theorem core (S : Model) : NormedSpace.Core ℝ (X S) where
  norm_nonneg := positive
  norm_smul a x := by
    apply le_antisymm
    · rw [norm_iff]
      intro i j h
      rw [cost_smul]
      exact mul_le_mul_of_nonneg_left (cost_bound x h) (norm_nonneg _)
    by_cases h : a = 0
    · simpa [h] using positive (a • x)
    rw [mul_comm,← le_div_iff₀ (norm_pos_iff.mpr h),norm_iff]
    intro i j l
    rw [le_div_iff₀' (norm_pos_iff.mpr h),← cost_smul]
    exact cost_bound _ l
  norm_triangle x y := by
    rw [norm_pair]
    intro i j h
    rw [map_add,map_add]
    linarith [(norm_pair x _).mp le_rfl i j h,(norm_pair y _).mp le_rfl i j h,
      norm_add_le (block S i x) (block S i y),
      mul_le_mul_of_nonneg_left (norm_add_le (block S j x) (block S j y)) (wp S i).le]
  norm_eq_zero_iff x := by
    constructor
    · intro e
      apply block_ext
      intro i
      rw [map_zero]
      exact norm_le_zero_iff.mp (by simpa [e] using first_bound x i)
    rintro rfl
    exact le_antisymm (by simpa using norm_view (0 : X S)) (positive _)

instance : NormedAddCommGroup (X S) := .ofCore (core S)
instance : NormedSpace ℝ (X S) := .ofCore (core S)

theorem view_bound (x : X S) : ‖view S x‖ ≤ ‖x‖ * (1 + S.c) := by
  have a := S.pos
  apply of_parts (by positivity)
  intro i
  exact (first_bound x i).trans
    (mul_le_mul_of_nonneg_left (by linarith [wc S i]) (norm_nonneg _))

theorem unit_bound {x : X S} (h : ‖x‖ ≤ 1) (i) :
    ‖block S i x‖ ≤ 1 + weight S i :=
  (first_bound x i).trans (mul_le_of_le_one_left (by linarith [wp S i]) h)

theorem pair_bound {x : X S} (h : ‖x‖ ≤ 1) (u : i < j) :
    ‖block S i x‖ + weight S i * ‖block S j x‖ ≤ 1 + weight S i := by
  simpa using (norm_pair x _).mp h _ _ u

end
end InfiniteFamilies.Coordinate.OrderedPairs
