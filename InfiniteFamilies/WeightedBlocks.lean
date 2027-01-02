import InfiniteFamilies.WeightedFaces
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Probability blocks witnessing a uniformly small overlap with later
blocks, for every positive restriction of the weight ideal. -/

namespace InfiniteFamilies.Coordinate
open Finset
open scoped Classical
noncomputable section

variable {W : Set (ℕ → ℝ)} {H : Set ℕ} {δ b : ℝ}

structure Rows (W : Set (ℕ → ℝ)) (H : Set ℕ) (δ : ℝ) where
  c : ℕ → Finset ℕ
  w : ℕ → ℕ → ℝ
  belongs : ∀ n, w n ∈ W
  inside : ∀ n, (c n : Set ℕ) ⊆ H
  face : ∀ n, c n ∈ weightedFaces W
  positive : ∀ n, 0 < mass (c n) (w n)
  escape : ∀ n, ∀ x ∈ c n, n < x
  later : ∀ i j, i < j → ∀ x ∈ c i, ∀ y ∈ c j, x < y
  small : ∀ i j, i < j → ∀ x ∈ c i,
    ((x:ℝ)+1) * ((j:ℝ)+1) * ((j:ℝ)+2) ≤ δ * mass (c j) (w j)

theorem rows_exist (pt : PointFinite W) (big : ¬ FinWeights W H) (pd : 0 < δ) :
    Nonempty (Rows W H δ) := by
  have pick (j m : ℕ) :
      ∃ (s : Finset ℕ) (w : ℕ → ℝ), w ∈ W ∧ (s : Set ℕ) ⊆ H ∧ s ∈ weightedFaces W ∧
        0 < mass s w ∧ (∀ x ∈ s, j < x ∧ m < x) ∧
        ((m:ℝ)+1) * ((j:ℝ)+1) * ((j:ℝ)+2) ≤ δ * mass s w := by
    obtain ⟨k,large⟩ := exists_nat_gt ((((m:ℝ)+1) * ((j:ℝ)+1) * ((j:ℝ)+2))/δ)
    let n := max k (max j m + 1)
    obtain ⟨s,sub,late,face,w,hw,hi⟩ := large_face pt big n
    refine ⟨s,w,hw,sub,face,(Nat.cast_nonneg _).trans_lt hi,
      fun x hx => by have := late x hx; unfold n at *; omega,?_⟩
    rw [← div_le_iff₀' pd]
    exact (large.le.trans (Nat.cast_le.mpr (le_max_left _ _))).trans hi.le
  choose f g ok using pick
  let m : ℕ → ℕ := Nat.rec 0 fun j t => max t ((f j t).sup id)
  have succ (j) : m (j+1) = max (m j) ((f j (m j)).sup id) := rfl
  have mono : Monotone m := monotone_nat_of_le_succ (fun _ => le_max_left _ _)
  have lt (i j) (h : i < j) (x) (hx : x ∈ f i (m i)) : x ≤ m j := by
    apply le_trans _ (mono h)
    rw [succ]
    exact (le_sup (f := id) hx).trans (le_max_right _ _)
  refine ⟨fun i => f i (m i),fun i => g i (m i),fun i => (ok i _).1,
    fun i => (ok i _).2.1,fun i => (ok i _).2.2.1,fun i => (ok i _).2.2.2.1,
    fun i x hx => ((ok i _).2.2.2.2.1 x hx).1,?_,?_⟩
  · exact fun i j h x hx y hy => (lt i j h x hx).trans_lt ((ok j _).2.2.2.2.1 y hy).2
  · intro i j h x hx
    apply le_trans _ (ok j (m j)).2.2.2.2.2
    have h' := lt i j h x hx
    gcongr

namespace Rows
variable (p : Rows W H δ) {a : ℕ → ℝ}

theorem unique {i j x : ℕ} (hi : x ∈ p.c i) (hj : x ∈ p.c j) : i = j :=
  le_antisymm (le_of_not_gt fun lt => (p.later j i lt x hj x hi).false)
    (le_of_not_gt fun lt => (p.later i j lt x hi x hj).false)

def put (a : ℕ → ℝ) (x : ℕ) : ℝ :=
  if h : ∃ i, x ∈ p.c i then a h.choose * |p.w h.choose x| /
    mass (p.c h.choose) (p.w h.choose) else 0

def read (x : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ p.c n, x i

theorem on_block (a : ℕ → ℝ) {i x : ℕ} (h : x ∈ p.c i) :
    p.put a x = a i * |p.w i x| / mass (p.c i) (p.w i) := by
  have ex : ∃ j, x ∈ p.c j := ⟨i,h⟩
  rw [put,dite_eq_left ex,p.unique ex.choose_spec h]

theorem off_blocks (a : ℕ → ℝ) {x : ℕ} (h : ¬ ∃ i, x ∈ p.c i) : p.put a x = 0 := by
  simp [put,h]

theorem read_put (a : ℕ → ℝ) : p.read (p.put a) = a := by
  funext n
  unfold read
  rw [sum_congr (g := fun i => a n * |p.w n i| / mass (p.c n) (p.w n))
    rfl (fun _ hi => p.on_block a hi)]
  simp only [div_eq_mul_inv,← sum_mul,← mul_sum]
  change a n * mass (p.c n) (p.w n) * _ = _
  rw [mul_assoc,mul_inv_cancel₀ (p.positive _).ne',mul_one]

theorem part (a : ℕ → ℝ) (s : Finset ℕ) (i : ℕ) :
    mass (s ∩ p.c i) (p.put a) =
      |a i| * mass (s ∩ p.c i) (p.w i) / mass (p.c i) (p.w i) := by
  unfold mass
  simp only [div_eq_mul_inv,mul_sum,sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [p.on_block a (mem_inter.mp hx).2,abs_div,abs_mul,abs_abs,abs_of_pos (p.positive _)]
  rw [div_eq_mul_inv]
  rfl

end Rows
end
end InfiniteFamilies.Coordinate
