import InfiniteFamilies.PairResidual

/-! Interior points have weights from arbitrarily late layers, even when no extreme point realizes the supremum. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

namespace Track

variable (D : Track S) {s : ℝ} {f : Y S}

theorem remote (p : 0 ≤ t) (q : t ≤ 1) (u : 0 ≤ r) (v : r ≤ 1)
    (z : 1/2 ≤ r*(1-t)) (w : 0 ≤ s) (a : D.k < n)
    (c : weight S n ≤ 1-r) (d : s*(1+weight S n) ≤ 1/2)
    (y : s*(1+weight S n) ≤ D.escape t r) : Admits (r • D.point t) s := by
  have b : s ≤ 1/2 := (le_mul_of_one_le_right w (le_add_of_nonneg_right (wp S n).le)).trans d
  have h := D.head_budget p q u v z w b a d y
  have m := D.head_small p q u z w b a c
  have o : 0 ≤ 1-s := by linarith
  have F := D.missing_norm t r w n
  refine ⟨w,peak S n D.f,peak_extreme D.ext (D.sk.trans a.le),(norm_pair _ _).mpr ?_⟩
  intro l j e
  by_cases g : D.i ≤ l ∧ l ≤ D.k
  · by_cases f : D.i ≤ j ∧ j ≤ D.k
    · have A := (norm_pair (D.point t) 1).mp (D.unit p q) l j e
      have B := mul_le_mul_of_nonneg_left A u
      have C := mul_le_mul_of_nonneg_left (m j f.1 f.2) (wp S l).le
      have E := mul_le_of_le_one_left (mul_nonneg o (add_pos zero_lt_one (wp S l)).le) v
      linarith [m l g.1 g.2]
    rw [F j f]
    apply le_trans _ (h l g.1 g.2)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (amp_bound S n j) w) (wp S l).le)
  by_cases f : D.i ≤ j ∧ j ≤ D.k
  · have L : l < S.start := lt_of_not_ge (fun r => g ⟨D.first.le.trans r,e.le.trans f.2⟩)
    rw [before _ L,norm_zero,zero_add]
    have B := le_trans (le_add_of_nonneg_right (mul_nonneg (wp S j).le
      (mul_nonneg w (add_pos zero_lt_one (wp S n)).le))) (h j f.1 f.2)
    refine (mul_le_mul_of_nonneg_left B (wp S l).le).trans ?_
    have A := mul_le_of_le_one_right (wp S l).le (wo S j).le
    linarith [mul_le_mul_of_nonneg_left (show weight S l * weight S j ≤ 1 from A.trans (wo S l).le) o]
  rw [F l g,F j f]
  have A := mul_le_mul_of_nonneg_left (amp_pair S n l j e) w
  have B := mul_le_mul_of_nonneg_right (show s ≤ 1-s by linarith) (add_pos zero_lt_one (wp S l)).le
  linarith

def lowerCap (t r : ℝ) := min (D.escape t r) (1/2)

theorem remote_lower (p : 0 ≤ t) (q : t ≤ 1) (u : 0 ≤ r) (v : r < 1)
    (z : 1/2 ≤ r*(1-t)) (m : 0 ≤ D.lowerCap t r) :
    D.lowerCap t r ≤ coefficient (r • D.point t) := by
  let w (n) := D.lowerCap t r / (1+weight S n)
  have W : Tendsto w atTop (𝓝 (D.lowerCap t r)) := by
    have h : Tendsto (fun n => 1+weight S n) atTop (𝓝 (1+(0:ℝ))) :=
      tendsto_const_nhds.add (weight_zero S)
    simpa only [w,Pi.div_def,add_zero,div_one] using
      (tendsto_const_nhds (x := D.lowerCap t r)).div h (by norm_num)
  apply le_of_tendsto W
  filter_upwards [eventually_gt_atTop D.k,(weight_zero S).eventually
    (gt_mem_nhds (sub_pos.mpr v))] with n a c
  have g := add_pos zero_lt_one (wp S n)
  have E : w n * (1+weight S n) = D.lowerCap t r := div_mul_cancel₀ _ g.ne'
  exact adm_coeff (D.remote p q u v.le z (div_nonneg m g.le) a c.le
    (E.trans_le (min_le_right _ _)) (E.trans_le (min_le_left _ _)))

end Track

end
end InfiniteFamilies.Coordinate.OrderedPairs
