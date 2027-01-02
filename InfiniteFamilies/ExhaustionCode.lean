import InfiniteFamilies.TailDerivative
import InfiniteFamilies.MeasureIdeals
import InfiniteFamilies.MatrixIdeal

/-!
Finite restrictions of lower semicontinuous submeasures on the naturals.
The exhaustive ideal only tests finite subsets of tails. We use the
submeasure presentation in Solecki's characterization of analytic P-ideals.
-/

namespace InfiniteFamilies.Coordinate
open Finset Filter Topology
open scoped Classical
noncomputable section

/-- The value on an infinite set is understood as the supremum over its
finite subsets. In particular there is no global finiteness hypothesis. -/
structure SubmeasureCode where
  val : Finset ℕ → ℝ
  zero : val ∅ = 0
  mono : ∀ {s t}, s ⊆ t → val s ≤ val t
  union : ∀ s t, val (s ∪ t) ≤ val s + val t

def ExhCode (φ : SubmeasureCode) (A : Set ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ s : Finset ℕ, (s : Set ℕ) ⊆ A →
    (∀ i ∈ s, N ≤ i) → φ.val s ≤ ε

def ExhRows (W : Set (ℕ → ℝ)) (A : Set ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ s : Finset ℕ, (s : Set ℕ) ⊆ A →
    (∀ i ∈ s, N ≤ i) → ∀ w ∈ W, mass s w ≤ ε

variable {φ : SubmeasureCode} {A : Set ℕ}

theorem SubmeasureCode.nonneg (φ : SubmeasureCode) (s : Finset ℕ) : 0 ≤ φ.val s :=
  φ.zero.symm.le.trans (φ.mono (empty_subset _))

def dropBudget (n : ℕ) : ℝ := 1 / ((n:ℝ)+1) - 1 / ((n:ℝ)+2)

theorem drop_pos (n : ℕ) : 0 < dropBudget n :=
  sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by linarith))

/-- Summable small pieces have exhaustive union. No order assumption
is imposed on the pieces. -/
theorem exh_union {s : ℕ → Finset ℕ} (h : ∀ n, φ.val (s n) ≤ dropBudget n) :
    ExhCode φ {i | ∃ n, i ∈ s n} := by
  intro ε pos
  obtain ⟨k,gt⟩ := exists_nat_gt (1/ε)
  have small : 1 / ((k:ℝ)+1) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ pos).mp gt]
  let d := (range k).biUnion s
  refine ⟨d.sup id + 1,fun t sub late => ?_⟩
  have past (i) (hi : i ∈ t) : ∃ n, k ≤ n ∧ i ∈ s n := by
    obtain ⟨n,mem⟩ := sub hi
    refine ⟨n,?_,mem⟩
    by_contra! lt
    have a : i ∈ d := mem_biUnion.mpr ⟨n,mem_range.mpr lt,mem⟩
    exact (Nat.not_succ_le_self _) ((late i hi).trans (le_sup (f := id) a))
  choose! f hf using past
  let u (n : ℕ) := (range n).biUnion fun j => s (k+j)
  have cost (n) : φ.val (u n) ≤ 1 / ((k:ℝ)+1) - 1 / ((k:ℝ)+n+1) := by
    induction n with
    | zero => simp [u,φ.zero]
    | succ n ih =>
      have e : u (n+1) = s (k+n) ∪ u n := by simp [u,range_add_one]
      rw [e]
      apply (φ.union _ _).trans
      have a := h (k+n)
      unfold dropBudget at a
      push_cast at a ⊢
      rw [show (k:ℝ)+(n+1)+1 = k+n+2 by ring]
      linarith
  apply le_trans _ small
  refine (φ.mono (t := u (t.sup f + 1)) ?_).trans
    ((cost _).trans (sub_le_self _ (by positivity)))
  intro i hi
  have a := hf i hi
  have le := le_sup (f := f) hi
  exact mem_biUnion.mpr ⟨f i - k,mem_range.mpr (by omega),by rw [Nat.add_sub_of_le a.1]; exact a.2⟩

end
end InfiniteFamilies.Coordinate
