import InfiniteFamilies.HistoryCapacity

/-! Each label is either cheap, negligible at this depth, or paid
for by one of the finitely many doubling bands. -/
namespace InfiniteFamilies.Coordinate.History
open Finset Filter Topology
open scoped Classical lp
noncomputable section
variable {s t h : Finset ℕ} {i j k n N : ℕ} {x g : ℕ → ℝ} {a b : ℝ}

theorem first_band (lo : a < b) (hi : b ≤ (2:ℝ)^n * a) :
    ∃ k ≤ n, b ≤ (2:ℝ)^k * a ∧ a ≤ 2 * ((2:ℝ)^k)⁻¹ * b := by
  induction n with
  | zero => simp at hi; exact False.elim (lo.not_ge hi)
  | succ n ih =>
    by_cases e : b ≤ (2:ℝ)^n * a
    · obtain ⟨k,h,u,v⟩ := ih e
      exact ⟨k,Nat.le_succ_of_le h,u,v⟩
    refine ⟨n+1,le_rfl,hi,?_⟩
    rw [pow_succ, mul_inv_rev,← mul_assoc,mul_inv_cancel₀ (by norm_num),one_mul,
      le_inv_mul_iff₀ (by positivity)]
    exact (not_le.mp e).le

theorem toll_nn (g : ℕ → ℝ) (k i : ℕ) : 0 ≤ toll g k i := by
  unfold toll
  split <;> norm_num

theorem gain_nn (g : ℕ → ℝ) (k) (x) (i) : 0 ≤ gain g k x i :=
  mul_nonneg (toll_nn _ _ _) (abs_nonneg _)

theorem point_band (p : Unit g) (hx : Below family x 1) (l : n < N)
    (h : Finset ℕ) (b : j ∈ range (size n)) :
    g n * |x (node n h j)| ≤ g n * flag n (g n) j + ((2:ℝ)^n)⁻¹ +
      ∑ k ∈ range N, 2 * ((2:ℝ)^k)⁻¹ * (rate n j * gain g k x (node n h j)) := by
  have bnd : |x (node n h j)| ≤ 1 := by simpa [mass] using hx _ (cover.1 (node n h j))
  have nn (k) (_ : k ∈ range N) :
      0 ≤ 2 * ((2:ℝ)^k)⁻¹ * (rate n j * gain g k x (node n h j)) :=
    mul_nonneg (by positivity) (mul_nonneg (rate_pos _ _).le (gain_nn _ _ _ _))
  have le := mul_le_of_le_one_right (p.1 n) bnd
  have small := mul_nonneg (p.1 n) (flag_nn n (g n) j)
  have add := add_nonneg small (show 0 ≤ ((2:ℝ)^n)⁻¹ by positivity)
  by_cases a : rate n j ≤ g n
  · apply le.trans
    apply le_add_of_le_of_nonneg _ (sum_nonneg nn)
    simp [flag,a]
  by_cases u : rate n j ≤ (2:ℝ)^n * g n
  · obtain ⟨k,hk,f,r⟩ := first_band (lt_of_not_ge a) u
    apply le_add_of_nonneg_of_le add
    apply le_trans _ (single_le_sum nn (mem_range.mpr (hk.trans_lt l)))
    have t : toll g k (node n h j) = 1 := by simp [toll,band,level_node,label_node,hk,f]
    rw [gain,t,one_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right r (abs_nonneg _)
  apply le_add_of_le_of_nonneg _ (sum_nonneg nn)
  apply le_add_of_nonneg_of_le small
  apply le.trans
  rw [← one_div,le_div_iff₀ (by positivity),mul_comm]
  exact (not_le.mp u).le.trans (rate_le b)

theorem block_abs (n) (x : ℕ → ℝ) :
    |block n x| ≤ block n (fun i => |x i|) := by
  refine abs_le.mpr ⟨neg_le.mp ?_,block_mono (fun _ _ _ _ => le_abs_self _)⟩
  rw [← neg_one_mul,← block_mul]
  exact block_mono (fun _ _ _ _ => by rw [neg_one_mul]; exact neg_le_abs _)

theorem band_average (p : Unit g) (hx : Below family x 1) (l : n < N) :
    g n * |block n x| ≤ (g n)^2 + ((2:ℝ)^n)⁻¹ +
      ∑ k ∈ range N, 2 * ((2:ℝ)^k)⁻¹ * income n (gain g k x) := by
  apply (mul_le_mul_of_nonneg_left (block_abs n x) (p.1 n)).trans
  have le := law_mono (n := n) (fun h _ => mean_mono (n := n) (fun j hj => point_band p hx l h hj))
  simp_rw [mean_mul,mean_add,mean_const,mean_sum,mean_mul,law_mul,law_add,law_const,
    law_sum,law_mul] at le
  apply le.trans
  apply add_le_add_left
  apply add_le_add_left
  rw [sq]
  exact mul_le_mul_of_nonneg_left (flag_upper _ (p.1 n)) (p.1 n)

end
end InfiniteFamilies.Coordinate.History
