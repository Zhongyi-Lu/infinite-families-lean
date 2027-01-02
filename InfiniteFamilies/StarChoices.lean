import InfiniteFamilies.CombinatorialDual
import Mathlib.Data.Finset.Powerset

/-! At each level a face must lie in a single star of the half-sized subsets. -/
namespace InfiniteFamilies.Coordinate.StarBoundary
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {n i j : ℕ} {s t : Finset ℕ}

def level (i : ℕ) := (Nat.unpair i).1
def vertices (n : ℕ) := range (2*(n+1))
def cards (n : ℕ) := (vertices n).powersetCard (n+1)
def code (n : ℕ) (s : Finset ℕ) := Nat.pair n (Encodable.encode s)
def hand (i : ℕ) : Finset ℕ :=
  let s := (Encodable.decode (α := Finset ℕ) (Nat.unpair i).2).getD ∅
  if s ∈ cards (level i) then s else range (level i + 1)

theorem level_code (n s) : level (code n s) = n := by simp [level,code]

theorem hand_code (h : s ∈ cards n) : hand (code n s) = s := by
  simp [hand,code,level,Encodable.encodek,h]

theorem valid (i : ℕ) : hand i ∈ cards (level i) := by
  unfold hand
  dsimp only
  split
  · assumption
  apply mem_powersetCard.mpr
  exact ⟨range_mono (by omega),card_range _⟩

def family : Set (Finset ℕ) :=
  {s | ∀ n, ∃ j, ∀ i ∈ s, level i = n → j ∈ hand i}

theorem cover : FullCover family := by
  constructor
  · intro i n
    have a := (mem_powersetCard.mp (valid i)).2
    obtain ⟨j,h⟩ := card_pos.mp (show 0 < (hand i).card by omega)
    exact ⟨j,fun k hk _ => by rw [mem_singleton.mp hk]; exact h⟩
  intro s a t h n
  obtain ⟨j,b⟩ := a n
  exact ⟨j,fun i hi => b i (h hi)⟩

theorem average (x : ℕ → ℝ) (s : Finset ℕ) (n) :
    ∃ j : ℕ, mass (s.filter (fun i => level i = n)) x ≤
      2 * ∑ i ∈ s with level i = n, (if j ∈ hand i then |x i| else 0) := by
  let t := s.filter (fun i => level i = n)
  let f (j : ℕ) := ∑ i ∈ t, if j ∈ hand i then |x i| else 0
  obtain ⟨j,_,h⟩ := exists_max_image (vertices n) f
    (by simp [vertices])
  have e : ∑ j ∈ vertices n, f j = ((n:ℝ)+1) * mass t x := by
    unfold f
    rw [sum_comm,mass,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have a := valid i
    rw [(mem_filter.mp hi).2] at a
    obtain ⟨sub,c⟩ := mem_powersetCard.mp a
    rw [← sum_filter,show (vertices n).filter (· ∈ hand i) = hand i by
      ext k; simp only [mem_filter]; exact and_iff_right_of_imp fun r => sub r,
      sum_const,nsmul_eq_mul,c,Nat.cast_add,Nat.cast_one]
  have l := sum_le_card_nsmul _ _ _ h
  rw [e,vertices,card_range,nsmul_eq_mul] at l
  push_cast at l
  refine ⟨j,?_⟩
  change mass t x ≤ 2 * f j
  exact le_of_mul_le_mul_left (by linarith : ((n:ℝ)+1)*mass t x ≤ ((n:ℝ)+1)*(2*f j))
    (by positivity)

end
end InfiniteFamilies.Coordinate.StarBoundary
