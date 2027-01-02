import InfiniteFamilies.HistoryBands

/-! Uniform finite estimates and absolute convergence of the series
defining a bounded functional on the entire space. -/
namespace InfiniteFamilies.Coordinate.History
open Finset Filter Topology
open scoped Classical lp
noncomputable section
variable {s t h : Finset ℕ} {i j k n N : ℕ} {x g : ℕ → ℝ} {a b : ℝ}

theorem geometric (s : Finset ℕ) : ∑ n ∈ s, ((2:ℝ)^n)⁻¹ ≤ 2 := by
  simpa using SquareBlocks.rectangle_error 0 s

theorem upper_partial (p : Unit g) (hx : Below family x 1) (N : ℕ) :
    ∑ n ∈ range N, g n * |block n x| ≤ 11 := by
  apply (sum_le_sum fun _ hn => band_average p hx (mem_range.mp hn)).trans
  rw [sum_add_distrib,sum_add_distrib,sum_comm (s := range N) (t := range N)]
  have e : ∑ k ∈ range N, ∑ n ∈ range N, 2 * ((2:ℝ)^k)⁻¹ * income n (gain g k x) ≤
      4 * ∑ k ∈ range N, ((2:ℝ)^k)⁻¹ := by
    rw [mul_sum]
    apply sum_le_sum
    intro k _
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (gain_sum hx p N k) (by positivity :
      0 ≤ 2 * ((2:ℝ)^k)⁻¹)).trans_eq (by ring)
  linarith [p.2 (range N),geometric (range N)]

theorem upper (p : Unit g) (hx : Below family x 1) (s : Finset ℕ) :
    ∑ n ∈ s, g n * |block n x| ≤ 11 := by
  have sub : s ⊆ range (s.sup id + 1) := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  exact (sum_le_sum_of_subset_of_nonneg sub
    (fun i _ _ => mul_nonneg (p.1 i) (abs_nonneg _))).trans (upper_partial p hx _)

abbrev H := ℓ²(ℕ,ℝ)
abbrev X := Dual.X cover

def normalized (a : H) (i : ℕ) := ‖a‖⁻¹ * |a i|

theorem normalized_unit (a : H) : Unit (normalized a) := by
  refine ⟨fun i => mul_nonneg (by positivity) (abs_nonneg _),fun s => ?_⟩
  simp_rw [normalized,mul_pow,← mul_sum]
  apply (mul_le_mul_of_nonneg_left (SquareBlocks.square_sum_le a s) (by positivity :
    0 ≤ (‖a‖⁻¹)^2)).trans
  by_cases p : a = 0
  · simp [p]
  rw [← mul_pow,inv_mul_cancel₀ (norm_ne_zero_iff.mpr p),one_pow]

theorem bilinear_bound (a : H) (y : X) (s : Finset ℕ) :
    ∑ i ∈ s, |a i * block i y.val| ≤ (11 * ‖a‖) * ‖y‖ := by
  by_cases pa : a = 0
  · simp [pa]
  by_cases py : y = 0
  · subst y
    have z (i) : block i (0 : X).val = 0 := block_const i 0
    simp [z]
  have p := norm_pos_iff.mpr pa
  have q := norm_pos_iff.mpr py
  have b : Below family (‖y‖⁻¹ • y).val 1 := by
    apply (Space.norm_le_iff _ _).mp
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ q.ne']
  have le := upper (normalized_unit a) b s
  have eq : (‖y‖⁻¹ • y).val = fun i => ‖y‖⁻¹ * y.val i := rfl
  rw [eq] at le
  have term (i) : normalized a i * |block i (fun j => ‖y‖⁻¹ * y.val j)| =
      ‖a‖⁻¹ * (‖y‖⁻¹ * |a i * block i y.val|) := by
    rw [normalized,block_mul,abs_mul,abs_of_pos (inv_pos.mpr q),abs_mul]
    ring
  simp_rw [term,← mul_sum] at le
  rw [inv_mul_le_iff₀ p,inv_mul_le_iff₀ q] at le
  exact le.trans_eq (by ring)

theorem bilinear_sum (a : H) (y : X) : Summable fun i => a i * block i y.val :=
  Summable.of_abs (summable_of_sum_le (fun _ => abs_nonneg _) (bilinear_bound a y))

end
end InfiniteFamilies.Coordinate.History
