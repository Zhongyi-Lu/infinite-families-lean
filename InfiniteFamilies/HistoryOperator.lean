import InfiniteFamilies.HistoryUpper

/-! The infinite series defines a continuous linear operator from
real Hilbert space into the full continuous dual of the history space. -/
namespace InfiniteFamilies.Coordinate.History
open Finset Filter Topology
open scoped Classical lp
noncomputable section
variable {s t h : Finset ℕ} {i j k n N : ℕ} {x g : ℕ → ℝ} {a b : ℝ}

abbrev Y := Dual.Star cover

def form (a : H) : X →ₗ[ℝ] ℝ where
  toFun y := ∑' i, a i * block i y.val
  map_add' := by
    intro y z
    have eq : (y+z).val = fun i => y.val i + z.val i := rfl
    simp_rw [eq,block_add,mul_add]
    exact (bilinear_sum a y).tsum_add (bilinear_sum a z)
  map_smul' := by
    intro c y
    have eq : (c • y).val = fun i => c * y.val i := rfl
    simp_rw [eq,block_mul,RingHom.id_apply,smul_eq_mul,mul_left_comm (a _) c]
    exact (bilinear_sum a y).tsum_const_smul c

theorem form_bound (a : H) (y : X) : ‖form a y‖ ≤ 11 * ‖a‖ * ‖y‖ := by
  have sm := (bilinear_sum a y).norm
  apply (norm_tsum_le_tsum_norm sm).trans
  apply sm.tsum_le_of_sum_le
  intro s
  simpa only [Real.norm_eq_abs] using bilinear_bound a y s

def action (a : H) : Y := (form a).mkContinuous (11*‖a‖) (form_bound a)

theorem action_apply (a : H) (y : X) : action a y = ∑' i, a i * block i y.val := rfl

def linear : H →ₗ[ℝ] Y where
  toFun := action
  map_add' := by
    intro a b
    apply ContinuousLinearMap.ext
    intro y
    simp only [action_apply,FunLike.coe_add,Pi.add_apply,add_mul]
    exact (bilinear_sum a y).tsum_add (bilinear_sum b y)
  map_smul' := by
    intro c a
    apply ContinuousLinearMap.ext
    intro y
    simp only [action_apply,FunLike.coe_smul,Pi.smul_apply,
      RingHom.id_apply,smul_eq_mul,mul_assoc]
    exact (bilinear_sum a y).tsum_const_smul c

theorem op_upper (a : H) : ‖linear a‖ ≤ 11 * ‖a‖ :=
  (linear a).opNorm_le_bound (by positivity) (form_bound a)

def embedding : H →L[ℝ] Y := linear.mkContinuous 11 op_upper

theorem lower_partial (a : H) (N : ℕ) :
    ‖a‖⁻¹ * (∑ i ∈ range N, |a i|^2) / 8 ≤ ‖embedding a‖ := by
  let y := testVector a (normalized a) N
  have e : embedding a y = ∑ i ∈ range N, a i * block i y.val := by
    change action a y = _
    rw [action_apply]
    apply tsum_eq_sum
    intro i hi
    rw [show block i y.val = 0 from test_zero _ _ (le_of_not_gt (mt mem_range.mpr hi)),mul_zero]
  have l := (le_abs_self (embedding a y)).trans (show |embedding a y| ≤ ‖embedding a‖ from by
    rw [← Real.norm_eq_abs]
    exact ((embedding a).le_opNorm y).trans
      (mul_le_of_le_one_right (norm_nonneg _) (test_norm _ _ _)))
  rw [e] at l
  apply le_trans _ l
  rw [mul_sum,sum_div]
  apply sum_le_sum
  intro i hi
  refine le_trans ?_ (test_lower (normalized_unit a) a (mem_range.mp hi))
  unfold normalized
  exact le_of_eq (by ring)

theorem embedding_lower (a : H) : ‖a‖ ≤ 8 * ‖embedding a‖ := by
  by_cases pa : a = 0
  · simp [pa]
  have t := (SquareBlocks.squares a).tendsto_sum_nat
  have h : ‖a‖⁻¹ * ‖a‖^2 / 8 ≤ ‖embedding a‖ := by
    exact le_of_tendsto (tendsto_const_nhds.mul t |>.div_const 8)
      (Eventually.of_forall (lower_partial a))
  rw [sq,← mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr pa),one_mul] at h
  linarith

end
end InfiniteFamilies.Coordinate.History
