import InfiniteFamilies.PrimalBlocks

/-! An active face meets at most one large term. On the selected
norm witnesses even the index of that term is prescribed. -/
namespace InfiniteFamilies.Coordinate.LocalPrimal
open Finset Filter Topology
open scoped Classical ZeroAtInfty lp
noncomputable section
variable {F : Set (Finset ℕ)} {hf : FullCover F} {Y : Submodule ℝ (Dual.X hf)}
  {J : Set (Finset ℕ)} {i j n : ℕ} {s : Finset ℕ} {b ε : ℝ}

variable {N : ℕ} (u : Chain Y J N)

theorem quiet (sub : J ⊆ F) (h : s ∈ J) (lt : i < j)
    (e : err i < mass s (u.y i).val.val) :
    mass s (u.y j).val.val ≤ err j := by
  apply (u.ok j).2.2.2.2.2.1 _ h
  by_contra! bad
  exact (not_le.mpr e) ((u.ok i).2.2.2.2.2.2 s (sub h) fun l hl =>
    (u.inc.monotone lt).trans (bad l hl))

theorem solo (ne : i ≠ j) :
    mass (u.t j) (u.y i).val.val ≤ err i := by
  rcases lt_or_gt_of_ne ne with h|h
  · exact (u.ok i).2.2.2.2.2.2 _ (u.ok j).2.2.1 fun l hl =>
      (u.inc.monotone h).trans ((u.ok j).2.2.2.2.1 l hl).1
  have eq : mass (u.t j) (u.y i).val.val = 0 := by
    apply sum_eq_zero
    intro l hl
    exact abs_eq_zero.mpr ((u.ok i).2.1 l
      (((u.ok j).2.2.2.2.1 l hl).2.trans_le (u.inc.monotone h)))
  exact eq.le.trans (err_pos _).le

theorem total (sub : J ⊆ F) (h : s ∈ J) (d : Finset ℕ) :
    ∑ i ∈ d, mass s (u.y i).val.val ≤ 2 := by
  by_cases p : ∃ i ∈ d, err i < mass s (u.y i).val.val
  · obtain ⟨i,hi,e⟩ := p
    rw [← add_sum_erase _ _ hi]
    have m := (u.y i).val.below _ (sub h)
    rw [(u.ok i).1] at m
    have r : ∑ j ∈ d.erase i, mass s (u.y j).val.val ≤ 1/8 := by
      refine le_trans ?_ (err_sum (d.erase i))
      refine sum_le_sum fun j hj => ?_
      rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with l|l
      · exact le_of_not_gt fun g => (not_le.mpr e) (quiet u sub h l g)
      exact quiet u sub h l e
    linarith
  push Not at p
  exact (sum_le_sum p).trans ((err_sum d).trans (by norm_num))

def combo (y : ℕ → Y) (a : ℕ → ℝ) (d : Finset ℕ) := ∑ i ∈ d, a i • y i

theorem estimate (y : ℕ → Y) (a : ℕ → ℝ) (d : Finset ℕ)
    (s : Finset ℕ) (h : ∀ i ∈ d, |a i| ≤ b) :
    mass s (combo y a d).val.val ≤ b * ∑ i ∈ d, mass s (y i).val.val := by
  unfold combo
  induction d using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty,mul_zero]
    exact le_of_eq (sum_eq_zero (s := s) (f := fun i => |(0 : Y).val.val i|) fun i _ => (abs_zero : |(0:ℝ)| = 0))
  | @insert i d hi ih =>
    rw [sum_insert hi,sum_insert hi,mul_add]
    apply (mass_add s ((a i) • (y i).val.val) (combo y a d).val.val).trans
    rw [mass_smul]
    exact add_le_add (mul_le_mul_of_nonneg_right (h _ (mem_insert_self _ _)) (mass_nonneg _ _))
      (ih fun j hj => h j (mem_insert_of_mem hj))
end
end InfiniteFamilies.Coordinate.LocalPrimal
