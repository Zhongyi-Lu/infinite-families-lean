import Mathlib.Data.Nat.Log
import InfiniteFamilies.DensityIdeal

/-! An explicit example beyond F-sigma: the ideal of ordinary
asymptotic density zero. The convention at index zero is immaterial. -/

namespace InfiniteFamilies.Coordinate.Density
open Finset
open scoped Classical
noncomputable section

variable {D : ℕ → Finset ℕ} {W : ℕ → Set (ℕ → ℝ)} {A : Set ℕ}

open Filter Topology

def dyadic (n : ℕ) := Ico (2^n) (2^(n+1) : ℕ)

def uniform (n : ℕ) : Set (ℕ → ℝ) := {fun _ => (2^n : ℝ)⁻¹}

def count (A : Set ℕ) (n : ℕ) : ℝ := ((range n).filter (· ∈ A)).card

def ZeroDensity (A : Set ℕ) : Prop :=
  Tendsto (fun n : ℕ => count A n / n) atTop (𝓝 0)

theorem apart : Apart dyadic := by
  intro i j ne
  refine disjoint_left.mpr fun x hi hj => ?_
  obtain ⟨a,b⟩ := mem_Ico.mp hi
  obtain ⟨c,d⟩ := mem_Ico.mp hj
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 2 > 0) lt).trans c)) b
  · exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 2 > 0) lt).trans a)) d

theorem count_mono (A : Set ℕ) : Monotone (count A) := by
  intro m n le
  unfold count
  exact_mod_cast card_le_card (filter_subset_filter (· ∈ A) (range_mono le))

theorem interval (A : Set ℕ) (n : ℕ) :
    mass ((dyadic n).filter (· ∈ A)) (fun _ => (2^n : ℝ)⁻¹) =
      (count A (2^(n+1)) - count A (2^n)) / 2^n := by
  have add := sum_range_add_sum_Ico (fun i : ℕ => if i ∈ A then (1:ℝ) else 0)
    (Nat.pow_le_pow_right (by decide : 2 > 0) (Nat.le_succ n))
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at add
  have sub : count A (2^(n+1)) - count A (2^n) =
      (((dyadic n).filter (· ∈ A)).card:ℝ) := by
    unfold count dyadic
    linarith
  rw [sub,mass,sum_const,nsmul_eq_mul,abs_of_pos (by positivity),div_eq_mul_inv]

theorem zero_small (h : ZeroDensity A) : Small dyadic uniform A := by
  intro ε pos
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp h (ε/2) (by positivity)
  refine ⟨N,?_⟩
  rintro n le w hw
  have a := hN (2^(n+1)) (by have := Nat.lt_two_pow_self (n := n+1); omega)
  have nn (k) : 0 ≤ count A k := Nat.cast_nonneg _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (nn _) (Nat.cast_nonneg _)),
    div_lt_iff₀ (by positivity)] at a
  rw [show w = (fun _ => (2^n : ℝ)⁻¹) from Set.mem_singleton_iff.mp hw,interval,div_le_iff₀ (by positivity)]
  push_cast at a
  rw [pow_succ (2:ℝ)] at a
  linarith [nn (2^n)]

theorem small_zero (h : Small dyadic uniform A) : ZeroDensity A := by
  apply Metric.tendsto_atTop.mpr
  intro ε pos
  obtain ⟨N,hN⟩ := h (ε/4) (by positivity)
  have growth (n) (le : N ≤ n) : count A (2^n) ≤ count A (2^N) + ε/4 * 2^n := by
    induction n,le using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (by positivity)
    | succ n le ih =>
      have a := hN n le _ (Set.mem_singleton _)
      rw [interval,div_le_iff₀ (by positivity)] at a
      rw [pow_succ (2:ℝ)]
      linarith
  obtain ⟨k,hi⟩ := exists_nat_gt (count A (2^N) / (ε/2))
  refine ⟨max k (2^N),fun m le => ?_⟩
  have mp := (Nat.two_pow_pos N).trans_le ((le_max_right _ _).trans le)
  let n := Nat.log 2 m
  have lo : 2^n ≤ m := Nat.pow_log_le_self _ mp.ne'
  have up : m < 2^(n+1) := Nat.lt_pow_succ_log_self (by decide) _
  have ln : N ≤ n := by
    by_contra! lt
    exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 2 > 0) lt).trans
      ((le_max_right _ _).trans le))) up
  have init : count A (2^N) < m * (ε/2) :=
    (div_lt_iff₀ (by positivity)).mp (hi.trans_le (Nat.cast_le.mpr ((le_max_left _ _).trans le)))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
    div_lt_iff₀ (by positivity)]
  have bound := (count_mono A up.le).trans (growth _ (Nat.le_succ_of_le ln))
  rw [pow_succ (2:ℝ)] at bound
  have lo' : (2:ℝ)^n ≤ m := by exact_mod_cast lo
  nlinarith

theorem zero_ideal : ByNoCopy {A | ZeroDensity A} :=
  ⟨_,full apart uniform,fun A => (show ZeroDensity A ↔ Small dyadic uniform A from
    ⟨zero_small,small_zero⟩).trans (small_iff apart uniform A)⟩

end
end InfiniteFamilies.Coordinate.Density
