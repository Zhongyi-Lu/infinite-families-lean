import InfiniteFamilies.HistoryAverage

/-! The fraction of labels below a threshold. Marked successful
labels incur a quadratic cost, with summable rounding error. -/
namespace InfiniteFamilies.Coordinate.History
open Finset Filter Topology
open scoped Classical lp
noncomputable section
variable {s t h : Finset ℕ} {i j k n N : ℕ} {x g : ℕ → ℝ} {a b : ℝ}

def flag (n : ℕ) (a : ℝ) (j : ℕ) : ℝ := if rate n j ≤ a then 1 else 0

theorem flag_nn (n a j) : 0 ≤ flag n a j := by unfold flag; split <;> simp

theorem flag_mean (n : ℕ) (a : ℝ) :
    mean n (flag n a) = ((((range (size n)).filter (fun j => rate n j ≤ a)).card:ℝ) / size n) := by
  simp [mean,flag]

theorem flag_upper (n) (p : 0 ≤ a) : mean n (flag n a) ≤ a := by
  rw [flag_mean,div_le_iff₀ (sz n)]
  have sub : (range (size n)).filter (fun j => rate n j ≤ a) ⊆ range ⌊a * size n⌋₊ := by
    intro j hj
    have h := (div_le_iff₀ (sz n)).mp (mem_filter.mp hj).2
    exact mem_range.mpr (Nat.le_floor h)
  have h := card_le_card sub
  rw [card_range] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (mul_nonneg p (sz _).le))

theorem success_upper (n) (p : 0 ≤ a) :
    mean n (fun j => rate n j * flag n a j) ≤ a^2 := by
  rw [sq]
  apply le_trans _ (mul_le_mul_of_nonneg_left (flag_upper n p) p)
  rw [← mean_mul]
  apply mean_mono
  intro i _
  unfold flag
  split <;> simp [*]

def mark (g : ℕ → ℝ) (n : ℕ) := g n / 4 + (size n:ℝ)⁻¹

theorem mark_lb (p : 0 ≤ g n) (l : g n ≤ 1) :
    g n / 4 ≤ mean n (flag n (mark g n)) := by
  let y := g n / 4 * (size n:ℝ)
  have py := sz n
  have yl : y < size n := mul_lt_of_lt_one_left py (by linarith)
  have pn : 0 ≤ y := by unfold y; positivity
  have le := (Nat.floor_lt pn).mpr yl
  have sub : range (⌊y⌋₊ + 1) ⊆ (range (size n)).filter (fun j => rate n j ≤ mark g n) := by
    intro j hj
    have b := mem_range.mp hj
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),(div_le_iff₀ py).mpr ?_⟩
    have c : (j:ℝ) ≤ y := (Nat.cast_le.mpr (Nat.le_of_lt_succ b)).trans (Nat.floor_le pn)
    rw [mark,add_mul,inv_mul_cancel₀ py.ne',Nat.cast_add,Nat.cast_one]
    exact add_le_add_left c _
  rw [flag_mean,le_div_iff₀ py]
  refine le_trans ?_ (Nat.cast_le.mpr (card_le_card sub))
  rw [card_range,Nat.cast_add,Nat.cast_one]
  exact (Nat.lt_floor_add_one y).le

def Unit (g : ℕ → ℝ) :=
  (∀ n, 0 ≤ g n) ∧ ∀ s : Finset ℕ, ∑ n ∈ s, (g n)^2 ≤ 1

theorem Unit.le (h : Unit g) (n : ℕ) : g n ≤ 1 := by
  have q := h.2 {n}
  rw [sum_singleton] at q
  nlinarith

theorem Unit.mark_cost (h : Unit g) (s : Finset ℕ) :
    ∑ n ∈ s, (mark g n)^2 ≤ 1/2 := by
  have pt (n) : (mark g n)^2 ≤ 1/8 * (g n)^2 + 2 * ((2:ℝ)^(n+4))⁻¹ := by
    have e : (size n:ℝ) = 2^(n+4) := by simp [size]
    have ub : (1:ℝ) ≤ 2^(n+4) := one_le_pow₀ (by norm_num)
    have hi : ((2:ℝ)^(n+4))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ub
    have lo : 0 ≤ ((2:ℝ)^(n+4))⁻¹ := by positivity
    rw [mark,e]
    nlinarith [sq_nonneg (g n / 4 - ((2:ℝ)^(n+4))⁻¹)]
  apply (sum_le_sum (fun i _ => pt i)).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith [h.2 s,SquareBlocks.rectangle_error 4 s]

end
end InfiniteFamilies.Coordinate.History
