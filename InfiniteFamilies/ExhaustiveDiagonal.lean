import InfiniteFamilies.ExhaustiveIdeal
import InfiniteFamilies.RowSubmeasure

/-! The P property via a summable sequence of tail budgets. -/

namespace InfiniteFamilies.Coordinate
open Finset Filter Topology
open scoped Classical
noncomputable section

variable {φ : SubmeasureCode} {I : Set (Set ℕ)}

private theorem tail_cover (g : ℕ → Set ℕ)
    (bd : ∀ n, ∀ s : Finset ℕ, (s : Set ℕ) ⊆ g n → φ.val s ≤ dropBudget n)
    (k : ℕ) (t : Finset ℕ) (sub : ∀ i ∈ t, ∃ n, k ≤ n ∧ i ∈ g n) :
    φ.val t ≤ 1 / ((k:ℝ)+1) := by
  choose! f hf using sub
  let s (n : ℕ) := t.filter (· ∈ g n)
  let u (n : ℕ) := (range n).biUnion fun j => s (k+j)
  have cost (n) : φ.val (u n) ≤ 1 / ((k:ℝ)+1) - 1 / ((k:ℝ)+n+1) := by
    induction n with
    | zero => simp [u,φ.zero]
    | succ n ih =>
      have e : u (n+1) = s (k+n) ∪ u n := by simp [u,range_add_one]
      rw [e]
      apply (φ.union _ _).trans
      have a := bd (k+n) (s (k+n)) (fun _ h => (mem_filter.mp h).2)
      unfold dropBudget at a
      push_cast at a ⊢
      rw [show (k:ℝ)+(n+1)+1 = k+n+2 by ring]
      linarith
  refine (φ.mono (t := u (t.sup f + 1)) ?_).trans
    ((cost _).trans (sub_le_self _ (by positivity)))
  intro i hi
  have a := hf i hi
  have le := le_sup (f := f) hi
  refine mem_biUnion.mpr ⟨f i - k,mem_range.mpr (by omega),?_⟩
  rw [Nat.add_sub_of_le a.1]
  exact mem_filter.mpr ⟨hi,a.2⟩

theorem ExhCode.diagonal (f : ℕ → Set ℕ) (hf : ∀ i, ExhCode φ (f i)) :
    ∃ B, ExhCode φ B ∧ ∀ i, (f i \ B).Finite := by
  choose cut ok using fun n => hf n _ (drop_pos n)
  let g (n : ℕ) := {i | i ∈ f n ∧ cut n ≤ i}
  have bd (n) (s : Finset ℕ) (h : (s : Set ℕ) ⊆ g n) : φ.val s ≤ dropBudget n :=
    ok n s (fun _ hi => (h hi).1) (fun _ hi => (h hi).2)
  let B := {i | ∃ n, i ∈ g n}
  let H (k : ℕ) := {i | ∃ n, n < k ∧ i ∈ g n}
  have head (k) : ExhCode φ (H k) := by
    induction k with
    | zero => exact of_finite (by simp [H])
    | succ k ih =>
      apply (ih.join (hf k)).down
      rintro i ⟨n,lt,mem⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with h|rfl
      · exact Or.inl ⟨n,h,mem⟩
      exact Or.inr mem.1
  refine ⟨B,?_,?_⟩
  · intro ε p
    obtain ⟨k,gt⟩ := exists_nat_gt (1/(ε/2))
    have tiny : 1 / ((k:ℝ)+1) ≤ ε/2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [(div_lt_iff₀ (half_pos p)).mp gt]
    obtain ⟨N,early⟩ := head k _ (half_pos p)
    refine ⟨N,fun t sub late => ?_⟩
    let d := t.filter (· ∈ H k)
    have a := early d (fun _ h => (mem_filter.mp h).2)
      (fun i hi => late i (mem_filter.mp hi).1)
    have b : φ.val (t \ d) ≤ ε/2 := by
      apply le_trans _ tiny
      apply tail_cover g bd
      intro i hi
      obtain ⟨h,nh⟩ := mem_sdiff.mp hi
      obtain ⟨n,mem⟩ := sub h
      exact ⟨n,le_of_not_gt fun lt => nh (mem_filter.mpr ⟨h,n,lt,mem⟩),mem⟩
    have e := φ.union (t \ d) d
    rw [sdiff_union_of_subset (filter_subset _ _)] at e
    linarith
  · intro i
    apply (Set.finite_Iio (cut i)).subset
    exact fun j hj => lt_of_not_ge fun le => hj.2 ⟨i,hj.1,le⟩

theorem analyticP_of_exh (eq : ∀ A, A ∈ I ↔ ExhCode φ A) (proper : Set.univ ∉ I) :
    AnalyticPIdeal I := by
  rw [show I = {A | ExhCode φ A} from Set.ext eq] at proper ⊢
  let : PolishSpace Branch := PolishSpace.mk
  exact ⟨proper,fun _ => ExhCode.of_finite,fun _ a _ sub => ExhCode.down a sub,
    fun _ a _ b => ExhCode.join a b,ExhCode.diagonal,(exh_borel φ).analyticSet⟩

end
end InfiniteFamilies.Coordinate
