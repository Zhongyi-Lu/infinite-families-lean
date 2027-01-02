import InfiniteFamilies.CondensedMass

/-! Disjoint finite collections of usable dyadic blocks, with an
arbitrarily prescribed total mass and summably small individual terms. -/

namespace InfiniteFamilies.Coordinate
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Crossing
open Density
variable {F : Set (Finset ℕ)} {w : ℕ → ℝ} {A : Set ℕ}

variable {q : ℕ → ℝ} {η : ℝ}

theorem pool_exists (nn : ∀ j, 0 ≤ q j) (div : ¬ Summable (kept q η))
    (N : ℕ) (R : ℝ) :
    ∃ d : Finset ℕ, (∀ j ∈ d, N ≤ j) ∧ (∀ j ∈ d, usable q η j) ∧
      R ≤ ∑ j ∈ d, q j := by
  have large : ∃ s : Finset ℕ, R ≤ ∑ j ∈ s, kept q η (j+N) := by
    by_contra! h
    apply div
    rw [← summable_nat_add_iff N]
    refine summable_of_sum_le (c := R) ?_ (fun s => (h s).le)
    intro j
    change 0 ≤ kept q η (j+N)
    unfold kept
    split
    · exact nn _
    exact le_rfl
  obtain ⟨s,h⟩ := large
  refine ⟨(s.image (· + N)).filter (usable q η),?_,fun _ hi => (mem_filter.mp hi).2,?_⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp hj).1
    omega
  have inj : Set.InjOn (fun i : ℕ => i+N) (↑s : Set ℕ) :=
    fun _ _ _ _ e => Nat.add_right_cancel e
  rw [sum_filter,sum_image inj]
  exact h

structure Pools (q : ℕ → ℝ) (R : ℝ) where
  d : ℕ → Finset ℕ
  late : ∀ i, ∀ j ∈ d i, i ≤ j
  apart : Density.Apart d
  good : ∀ i, ∀ j ∈ d i, usable q (1 / (mesh i : ℝ)) j
  large : ∀ i, R ≤ ∑ j ∈ d i, q j

theorem has_pools (nn : ∀ j, 0 ≤ q j) (up : ∀ j, q (j+1) ≤ 2*q j)
    (div : ¬ Summable q) (low : ¬ PositiveLowerBound q) (R : ℝ) :
    Nonempty (Pools q R) := by
  have ex (i N : ℕ) := pool_exists nn (kept_diverges (η := 1 / (mesh i : ℝ))
    nn up div low (by unfold mesh; positivity)) N R
  choose d late ok big using ex
  let cut : ℕ → ℕ := Nat.rec 0 (fun i n => n + (d i n).sup id + 1)
  have step (i) : cut (i+1) = cut i + (d i (cut i)).sup id + 1 := rfl
  have inc : StrictMono cut := strictMono_nat_of_lt_succ fun i => by rw [step]; omega
  have pre {i j : ℕ} (h : i < j) : Disjoint (d i (cut i)) (d j (cut j)) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have a : x ≤ (d i (cut i)).sup id := le_sup (f := id) hx
    have b := (inc.monotone (show i+1 ≤ j from h)).trans (late j (cut j) x hy)
    rw [step] at b
    omega
  refine ⟨⟨fun i => d i (cut i),fun i j h => (inc.id_le _).trans (late _ _ j h),
    ?_,fun i => ok _ _,fun i => big _ _⟩⟩
  intro i j ne
  rcases lt_or_gt_of_ne ne with h|h
  · exact pre h
  exact (pre h).symm

theorem approximate_sum {d : Finset ℕ} {x : ℝ} (p : 0 ≤ x) (bd : x ≤ ∑ j ∈ d, q j)
    (small : ∀ j ∈ d, q j ≤ η) (nonneg : 0 ≤ η) :
    ∃ v ⊆ d, (∑ j ∈ v, q j) ≤ x ∧ x ≤ (∑ j ∈ v, q j) + η := by
  let S := d.powerset.filter fun u => (∑ j ∈ u, q j) ≤ x
  have ne : S.Nonempty := ⟨∅,by simp [S,p]⟩
  obtain ⟨v,hv,maximal⟩ := exists_max_image S card ne
  obtain ⟨a,b⟩ := mem_filter.mp hv
  have sub := mem_powerset.mp a
  refine ⟨v,sub,b,?_⟩
  by_contra! lt
  have e : v ≠ d := by rintro rfl; linarith
  obtain ⟨i,hi,ni⟩ := Set.not_subset.mp (show ¬ (d : Set ℕ) ⊆ (v : Set ℕ) from
    fun h => e (Subset.antisymm sub h))
  have good : insert i v ∈ S := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset hi sub),?_⟩
    rw [sum_insert ni]
    linarith [small i hi]
  have absurd := maximal _ good
  rw [card_insert_of_notMem ni] at absurd
  omega

end Crossing
end
end InfiniteFamilies.Coordinate
