import InfiniteFamilies.NoCopy
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
An intrinsic finite test for a coordinate copy of c₀. A sequence
of disjoint successive faces is charged by weights with a common
positive lower bound and uniformly bounded sums on each test.
-/

namespace InfiniteFamilies.Coordinate
open Finset
open scoped Classical
noncomputable section

variable {W : Set (ℕ → ℝ)} {H : Set ℕ} {δ b : ℝ}

variable {F : Set (Finset ℕ)}

/-- Rows need not have total mass exactly one. -/
structure TestMatrix (F : Set (Finset ℕ)) (H : Set ℕ) where
  s : ℕ → Finset ℕ
  w : ℕ → ℕ → ℝ
  C : ℝ
  r : ℝ
  pos : 0 < C
  low : 0 < r
  face : ∀ n, s n ∈ F
  sub : ∀ n, (s n : Set ℕ) ⊆ H
  big : ∀ n, r < mass (s n) (w n)
  later : ∀ i j, i < j → ∀ x ∈ s i, ∀ y ∈ s j, x < y
  bound : ∀ t ∈ F, ∀ n, ∑ j ∈ range n, mass (t ∩ s j) (w j) ≤ C

namespace TestMatrix
variable (M : TestMatrix F H)

theorem of_copy (full : FullCover F) (copy : ContainsC0 F H) : Nonempty (TestMatrix F H) := by
  obtain ⟨C,s,w,p,ok,lt,bd⟩ := disjoint_columns full copy
  exact ⟨s,w,C,1/2,p,by norm_num,fun i => (ok i).1,fun i => (ok i).2.1,
    fun i => (ok i).2.2,lt,bd⟩

theorem escape (i x : ℕ) (hx : x ∈ M.s i) : i ≤ x := by
  induction i generalizing x with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have ne : (M.s i).Nonempty := by
      by_contra! h
      have gt := M.low.trans (M.big i)
      simp [h,mass] at gt
    obtain ⟨y,hy⟩ := ne
    exact Nat.succ_le_of_lt ((ih _ hy).trans_lt (M.later _ _ i.lt_succ_self _ hy _ hx))

def put (a : ℕ → ℝ) (x : ℕ) : ℝ :=
  if h : ∃ i, x ∈ M.s i then a h.choose * M.w h.choose x / M.r else 0

theorem entry (a : ℕ → ℝ) {i x : ℕ} (h : x ∈ M.s i) :
    M.put a x = a i * M.w i x / M.r := by
  have ex : ∃ j, x ∈ M.s j := ⟨i,h⟩
  have eq : ex.choose = i :=
    le_antisymm (le_of_not_gt fun lt => (M.later _ _ lt x h x ex.choose_spec).false)
      (le_of_not_gt fun lt => (M.later _ _ lt x ex.choose_spec x h).false)
  rw [put,dite_eq_left ex,eq]

theorem linear : LinearOn NullSeq M.put := by
  constructor
  · intro a b _ _ x
    unfold put
    split <;> simp [add_mul,add_div]
  · intro c a _ x
    unfold put
    split <;> simp [mul_assoc,mul_div_assoc]

theorem part (a : ℕ → ℝ) (t : Finset ℕ) (j : ℕ) :
    mass (t ∩ M.s j) (M.put a) = |a j| / M.r * mass (t ∩ M.s j) (M.w j) := by
  unfold mass
  rw [mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [M.entry a (mem_inter.mp hx).2,abs_div,abs_mul,abs_of_pos M.low]
  ring

theorem upper {a : ℕ → ℝ} (ha : SupLE a b) : Below F (M.put a) (M.C/M.r*b) := by
  intro t ht
  have hb := (abs_nonneg _).trans (ha 0)
  let n := t.sup id + 1
  have pr := M.low
  calc
    _ ≤ ∑ j ∈ range n, mass (t ∩ M.s j) (M.put a) := by
      unfold mass
      have eq (j : ℕ) : t ∩ M.s j = t.filter fun x => x ∈ M.s j := by ext; simp
      simp_rw [eq,sum_filter]
      rw [sum_comm]
      refine sum_le_sum fun x hx => ?_
      by_cases on : ∃ i, x ∈ M.s i
      · obtain ⟨i,hi⟩ := on
        have mem : i ∈ range n := mem_range.mpr
          (Nat.lt_succ_of_le ((M.escape i x hi).trans (le_sup (f := id) hx)))
        exact (le_of_eq (ite_eq_left hi).symm).trans
          (single_le_sum (f := fun j => if x ∈ M.s j then |M.put a x| else 0)
            (fun _ _ => by split <;> simp) mem)
      · simp only [put,dite_eq_right on,abs_zero]
        exact sum_nonneg fun _ _ => by split <;> simp
    _ ≤ ∑ j ∈ range n, b/M.r * mass (t ∩ M.s j) (M.w j) := by
      refine sum_le_sum fun j _ => ?_
      rw [M.part]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (ha j) pr.le)
        (mass_nonneg _ _)
    _ ≤ b/M.r * M.C := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (M.bound _ ht n) (by positivity)
    _ = _ := by ring

theorem exhaust {a : ℕ → ℝ} (ha : NullSeq a) : InSubspace F H (M.put a) := by
  constructor
  · intro x hx
    have no : ¬ ∃ i, x ∈ M.s i := fun ⟨i,h⟩ => hx (M.sub i h)
    simp [put,no]
  intro ε pe
  have c := div_pos M.pos M.low
  let b := ε / (M.C/M.r)
  obtain ⟨N,hN⟩ := ha b (div_pos pe c)
  let t : ℕ → ℝ := fun j => if j < N then 0 else a j
  have small : SupLE t b := by
    intro j
    unfold t
    split
    · rw [abs_zero]; exact (div_pos pe c).le
    · exact hN j (by omega)
  refine ⟨(range N).biUnion M.s,fun s hs dis => ?_⟩
  have eq : mass s (M.put a) = mass s (M.put t) := by
    apply sum_congr rfl
    intro x hx
    by_cases h : ∃ i, x ∈ M.s i
    · obtain ⟨i,hi⟩ := h
      have late : ¬ i < N := fun lt =>
        disjoint_left.mp dis hx (mem_biUnion.mpr ⟨i,mem_range.mpr lt,hi⟩)
      rw [M.entry _ hi,M.entry _ hi]
      simp [t,late]
    · simp [put,h]
  rw [eq]
  exact (M.upper small s hs).trans (mul_div_cancel₀ _ c.ne').le

include M in
theorem copy : ContainsC0 F H := by
  refine ⟨_,div_pos M.pos M.low,M.put,M.linear,fun _ h => M.exhaust h,
    fun _ _ _ h => M.upper h,?_⟩
  intro a _ b h i
  have le := M.part a (M.s i) i
  rw [inter_self] at le
  refine le_trans ?_ (h _ (M.face i))
  rw [le]
  calc
    |a i| = |a i| / M.r * M.r := (div_mul_cancel₀ _ M.low.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (M.big i).le
      (div_nonneg (abs_nonneg _) M.low.le)

end TestMatrix

theorem matrix_iff (full : FullCover F) (H : Set ℕ) :
    ContainsC0 F H ↔ Nonempty (TestMatrix F H) :=
  ⟨TestMatrix.of_copy full,fun ⟨M⟩ => M.copy⟩

end
end InfiniteFamilies.Coordinate
