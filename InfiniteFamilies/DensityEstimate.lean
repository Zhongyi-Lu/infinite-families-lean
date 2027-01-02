import InfiniteFamilies.DensityBlocks

namespace InfiniteFamilies.Coordinate.Density
open Finset
open scoped Classical
noncomputable section

variable {D : ℕ → Finset ℕ} {W : ℕ → Set (ℕ → ℝ)} {A : Set ℕ}

/-- Pay for the current term from the unused budget at the last hit. -/
theorem cost {a : ℕ → ℝ} {p : ℕ → ℕ} {b : ℝ} (pb : 0 < b)
    (inc : StrictMono p) (le : ∀ i, a i ≤ 1)
    (pay : ∀ i j, i < j → 0 < a i → a j ≤ b * loss (p i)) (n : ℕ) :
    ∑ j ∈ range n, a j ≤ 1 + b := by
  have step (n : ℕ) : (∑ j ∈ range n, a j ≤ 0) ∨
      ∃ i < n, 0 < a i ∧ ∑ j ∈ range n, a j ≤ 1 + b - b / ((p i:ℝ)+1) := by
    induction n with
    | zero => exact Or.inl (by simp)
    | succ n ih =>
      rw [sum_range_succ]
      by_cases ha : 0 < a n
      · refine Or.inr ⟨n,n.lt_succ_self,ha,?_⟩
        rcases ih with small | ⟨i,lt,pos,bd⟩
        · have h := div_le_self pb.le (by simp : (1:ℝ) ≤ p n + 1)
          linarith [le n]
        have k : (p i:ℝ)+2 ≤ (p n:ℝ)+1 := by
          have e : (p i:ℝ)+1 ≤ p n := by exact_mod_cast inc lt
          linarith
        have h := div_le_div_of_nonneg_left pb.le (by positivity) k
        have eq : b * loss (p i) = b / ((p i:ℝ)+1) - b / ((p i:ℝ)+2) := by
          unfold loss
          field_simp
          ring
        linarith [pay _ _ lt pos]
      · rcases ih with small | ⟨i,lt,pos,bd⟩
        · exact Or.inl (by linarith)
        exact Or.inr ⟨i,by omega,pos,by linarith⟩
  rcases step n with s | ⟨i,_,_,s⟩
  · linarith
  exact s.trans (sub_le_self _ (by positivity))

theorem choose_late (hd : Apart D) (P : ℕ → Prop) (large : ∀ N, ∃ n ≥ N, P n) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ (∀ i, P (p i)) ∧
      ∀ i j, i < j → ∀ x ∈ D (p i), ∀ y ∈ D (p j), x < y := by
  have step (n) : ∃ m, n < m ∧ P m ∧
      ∀ k ≥ m, ∀ x ∈ D n, ∀ y ∈ D k, x < y := by
    obtain ⟨N,h⟩ := past hd (range ((D n).sup id + 1))
    obtain ⟨m,hm,ok⟩ := large (max (n+1) N)
    refine ⟨m,by omega,ok,fun k hk x hx y hy => ?_⟩
    by_contra! bad
    have hi : x ≤ (D n).sup id := le_sup (f := id) hx
    exact disjoint_left.mp (h k (by omega)) (mem_range.mpr (by omega)) hy
  choose next good using step
  obtain ⟨k,_,ok⟩ := large 0
  let p (i : ℕ) : ℕ := Nat.rec k (fun _ a => next a) i
  have inc : StrictMono p := strictMono_nat_of_lt_succ fun i => (good (p i)).1
  refine ⟨p,inc,?_,fun i j lt => (good (p i)).2.2 _ (inc.monotone (show i+1 ≤ j from lt))⟩
  rintro (_|i)
  · exact ok
  exact (good (p i)).2.1

end
end InfiniteFamilies.Coordinate.Density
