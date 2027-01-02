import InfiniteFamilies.StarChoices

/-! The half-sum functional is continuous on the completion. Its norm is at most one. -/
namespace InfiniteFamilies.Coordinate.StarBoundary
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {n i j : ℕ} {s t : Finset ℕ}

abbrev X := Dual.X cover
abbrev Y := Dual.Star cover

theorem estimate (x : X) (s : Finset ℕ) : mass s x.val ≤ 2 * ‖x‖ := by
  choose j h using average x.val s
  let f (i) := if j (level i) ∈ hand i then |x.val i| else 0
  have bound (n) : (∑ i ∈ s with level i = n, |x.val i|) ≤
      2 * ∑ i ∈ s with level i = n, f i := by
    refine (h n).trans_eq (congrArg (2 * ·) (sum_congr rfl fun i hi => ?_))
    simp only [f,(mem_filter.mp hi).2]
  have a := sum_le_sum (s := s.image level) (fun n _ => bound n)
  have maps : ∀ i ∈ s, level i ∈ s.image level := fun _ hi => mem_image_of_mem _ hi
  rw [← mul_sum,sum_fiberwise_of_maps_to maps,sum_fiberwise_of_maps_to maps] at a
  refine a.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  unfold f
  rw [← sum_filter]
  refine x.below _ (fun n => ⟨j n,fun i hi e => ?_⟩)
  rw [← e]
  exact (mem_filter.mp hi).2

theorem series (x : X) : Summable x.val :=
  (summable_of_sum_le (f := fun i => |x.val i|) (fun _ => abs_nonneg _) (estimate x)).of_abs

def linear : X →ₗ[ℝ] ℝ where
  toFun x := (∑' i, x.val i) / 2
  map_add' x y := by
    change (∑' i, (x.val i + y.val i)) / 2 = _
    rw [(series x).tsum_add (series y),add_div]
  map_smul' c x := by
    change (∑' i, c * x.val i) / 2 = c * ((∑' i, x.val i) / 2)
    rw [(series x).tsum_mul_left c,mul_div_assoc]

theorem bound (x : X) : ‖linear x‖ ≤ 1 * ‖x‖ := by
  change ‖(∑' i, x.val i) / 2‖ ≤ _
  have h := norm_tsum_le_tsum_norm (f := x.val) (series x).norm
  simp only [Real.norm_eq_abs] at *
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have a := (series x).abs.tsum_le_of_sum_le (estimate x)
  linarith

def center : Y := linear.mkContinuous 1 bound

theorem center_le : ‖center‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound center zero_le_one bound

end
end InfiniteFamilies.Coordinate.StarBoundary
