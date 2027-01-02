import InfiniteFamilies.AnalyticCrossing
import Mathlib.Analysis.PSeries

/-! Even after discarding large or steeply falling terms, a divergent
condensed series with arbitrarily small terms still diverges. -/

namespace InfiniteFamilies.Coordinate
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Crossing
open Density
variable {F : Set (Finset ℕ)} {w : ℕ → ℝ} {A : Set ℕ}

variable {q : ℕ → ℝ} {η : ℝ}

def condensed (w : ℕ → ℝ) (j : ℕ) : ℝ := 2^j * w (2^j)

def PositiveLowerBound (q : ℕ → ℝ) : Prop := ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ j ≥ N, c ≤ q j

def usable (q : ℕ → ℝ) (η : ℝ) (j : ℕ) : Prop :=
  q j ≤ η ∧ q j ≤ 2*q (j+1)

def kept (q : ℕ → ℝ) (η : ℝ) (j : ℕ) : ℝ :=
  if usable q η j then q j else 0

theorem growth (h : Antitone w) (j : ℕ) :
    condensed w (j+1) ≤ 2 * condensed w j := by
  unfold condensed
  rw [pow_succ,mul_comm ((2:ℝ)^j),← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (h (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) (by positivity)

theorem kept_diverges (nn : ∀ j, 0 ≤ q j) (up : ∀ j, q (j+1) ≤ 2*q j)
    (div : ¬ Summable q) (low : ¬ PositiveLowerBound q) (p : 0 < η) :
    ¬ Summable (kept q η) := by
  intro fin
  have kn (j) : 0 ≤ kept q η j := by unfold kept; split; exact nn _; exact le_rfl
  obtain ⟨N,b⟩ := eventually_atTop.mp
    (fin.tendsto_atTop_zero.eventually (gt_mem_nhds (half_pos p)))
  unfold PositiveLowerBound at low
  push Not at low
  obtain ⟨m,hm,l⟩ := low η p N
  have stays (i : ℕ) : q (i+m) ≤ η := by
    induction i with
    | zero => simpa using l.le
    | succ i ih =>
      rw [Nat.succ_add]
      by_contra! high
      have step := up (i+m)
      have good : usable q η (i+m) := ⟨ih,by linarith⟩
      have a : kept q η (i+m) < η/2 := b _ (by omega)
      rw [kept,ite_eq_left good] at a
      linarith
  have recurrence (i : ℕ) :
      q (i+m+1) ≤ q (i+m)/2 + 2 * kept q η (i+m) := by
    have h := nn (i+m)
    by_cases u : usable q η (i+m)
    · rw [kept,ite_eq_left u]
      linarith [up (i+m)]
    have a : ¬ q (i+m) ≤ 2*q (i+m+1) := fun g => u ⟨stays i,g⟩
    linarith [kn (i+m)]
  apply div
  rw [← summable_nat_add_iff m]
  let r := fun i => kept q η (i+m)
  have sr : Summable r := (summable_nat_add_iff m).mpr fin
  apply summable_of_sum_range_le (c := 2*q m + 4*∑' i, r i) (fun _ => nn _)
  intro n
  have bnd : (∑ i ∈ range n, r i) ≤ ∑' i, r i :=
    sr.sum_le_tsum _ (fun _ _ => kn _)
  have h := sum_le_sum (s := range n) (fun i _ => recurrence i)
  rw [sum_add_distrib,← sum_div,← mul_sum] at h
  have e := sum_range_sub' (fun i => q (i+m)) n
  rw [sum_sub_distrib,zero_add] at e
  simp only [Nat.succ_add] at e
  unfold r at *
  linarith [nn (n+m)]

end Crossing
end
end InfiniteFamilies.Coordinate
