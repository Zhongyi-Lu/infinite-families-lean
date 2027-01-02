import InfiniteFamilies.HistoryCounterexample
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Block averages give the coordinates of the preadjoint. The same
first-hit support lifts an arbitrary finite truncation with controlled norm. -/
namespace InfiniteFamilies.Coordinate.History
open Finset Filter Topology
open scoped Classical lp
noncomputable section
variable {s t h : Finset ℕ} {i j k n N : ℕ} {x g : ℕ → ℝ} {a b : ℝ}

open InnerProductSpace
open scoped RealInnerProductSpace

def quotient : X →L[ℝ] H :=
  (toDual ℝ H).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp embedding.flip

theorem quotient_apply (y : X) (n : ℕ) : quotient y n = block n y.val := by
  have eq : ⟪quotient y, lp.single 2 n (1:ℝ)⟫ = embedding (lp.single 2 n (1:ℝ)) y :=
    toDual_symm_apply
  rw [real_inner_comm,lp.inner_single_left] at eq
  change _ = action _ _ at eq
  rw [action_apply,tsum_eq_single n] at eq
  · simpa [lp.single_apply] using eq
  intro j hj
  simp [lp.single_apply,hj]

def chance (g : ℕ → ℝ) (n : ℕ) := mean n (flag n (mark g n)) * law n (live g)

theorem Unit.chance_le (p : Unit g) (n) : g n / 8 ≤ chance g n := by
  have a := mark_lb (p.1 n) (p.le n)
  rw [show g n / 8 = g n / 4 * (1/2) by ring]
  exact mul_le_mul a (p.live_bound n) (by norm_num) ((div_nonneg (p.1 n) (by norm_num)).trans a)

def target (a : H) (n : ℕ) := a n / chance (normalized a) n

theorem target_le (a : H) (n : ℕ) : |target a n| ≤ 8 * ‖a‖ := by
  by_cases e : a n = 0
  · simp [target,e]
  have pa : a ≠ 0 := fun h => e (by simp [h])
  have p := norm_pos_iff.mpr pa
  have le := (normalized_unit a).chance_le n
  change ‖a‖⁻¹ * |a n| / 8 ≤ chance (normalized a) n at le
  have pos := (show 0 < ‖a‖⁻¹ * |a n| / 8 by have := abs_pos.mpr e; positivity).trans_le le
  rw [target,abs_div,abs_of_pos pos,div_le_iff₀ pos]
  apply le_trans _ (mul_le_mul_of_nonneg_left le (show 0 ≤ 8 * ‖a‖ by positivity))
  exact le_of_eq (by field_simp)

def liftCoord (a : H) (N i : ℕ) :=
  if i ∈ first (normalized a) N then target a (level i) else 0

def liftVec (a : H) (N : ℕ) : X :=
  Space.make cover (x := liftCoord a N) (by
    let d := (range N).biUnion fun n => (states n).biUnion fun h =>
      (range (size n)).image (node n h)
    apply Space.finite_mem (fun i hi => (hi (Set.mem_univ i)).elim) (s := d)
    intro i hi
    apply ite_eq_right
    rintro ⟨n,l,h,e,j,b,rfl,_⟩
    exact hi (mem_biUnion.mpr ⟨n,mem_range.mpr l,mem_biUnion.mpr
      ⟨h,e,mem_image_of_mem _ b⟩⟩))

theorem lift_bound (a : H) (N : ℕ) : ‖liftVec a N‖ ≤ 8 * ‖a‖ := by
  apply (Space.norm_le_iff _ _).mpr
  intro s hs
  refine le_trans ?_ (mul_le_of_le_one_right (by positivity : 0 ≤ 8 * ‖a‖)
    (witness_unit a (normalized a) N s hs))
  change mass s (liftCoord a N) ≤ _
  unfold mass
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  by_cases h : i ∈ first (normalized a) N
  · simpa [liftCoord,witness,h,abs_orient] using target_le a (level i)
  simp [liftCoord,witness,h]

theorem lift_image (a : H) (N : ℕ) : quotient (liftVec a N) =
    ∑ i ∈ range N, lp.single 2 i (a i) := by
  ext n
  rw [quotient_apply,FunLike.coe_sum,Finset.sum_apply]
  simp only [lp.single_apply,Pi.single_apply]
  rw [sum_ite_eq]
  by_cases l : n < N
  · rw [ite_eq_left (mem_range.mpr l)]
    have e : block n (liftVec a N).val = target a n * chance (normalized a) n := by
      rw [chance,← law_mul,← law_mul]
      apply law_eq
      intro h b
      change mean n (fun j => liftCoord a N (node n h j)) = _
      rw [mul_comm (mean _ _) (live _ _),← mean_mul,← mean_mul]
      unfold mean
      congr 1
      apply sum_congr rfl
      intro j c
      by_cases w : clean (normalized a) h <;> by_cases r : rate n j ≤ mark (normalized a) n <;>
        simp [liftCoord,first_iff b c,l,w,r,level_node,flag,live]
    rw [e,target]
    by_cases d : a n = 0
    · simp [d]
    have pa : a ≠ 0 := fun h => d (by simp [h])
    have pos : 0 < normalized a n := mul_pos (inv_pos.mpr (norm_pos_iff.mpr pa)) (abs_pos.mpr d)
    exact div_mul_cancel₀ _ ((by positivity : 0 < normalized a n / 8).trans_le
      ((normalized_unit a).chance_le n)).ne'
  rw [ite_eq_right (mt mem_range.mp l)]
  refine Eq.trans (law_eq ?_) (law_const n 0)
  intro h b
  refine Eq.trans ?_ (mean_const n 0)
  change mean n (fun j => liftCoord a N (node n h j)) = _
  unfold mean
  congr 1
  exact sum_congr rfl fun j c => ite_eq_right (fun e => l ((first_iff b c).mp e).1)

end
end InfiniteFamilies.Coordinate.History
