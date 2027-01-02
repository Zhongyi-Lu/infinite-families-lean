import InfiniteFamilies.ColumnMatrix
import InfiniteFamilies.WeightedFaces

/-!
Every coordinate no-c₀ ideal is an intersection of row-null ideals.
Disjoint finite rows suffice, with row sums bounded above and away
from zero. The restriction need not itself be an Fσ ideal.
-/

namespace InfiniteFamilies.Coordinate
open Finset
open scoped Classical
noncomputable section

variable {W : Set (ℕ → ℝ)} {H : Set ℕ} {δ b : ℝ}

variable {F : Set (Finset ℕ)} {A : Set ℕ}

namespace TestMatrix
variable (M : TestMatrix F H)

def charge (n : ℕ) (A : Set ℕ) : ℝ := mass ((M.s n).filter (· ∈ A)) (M.w n)

theorem own (n : ℕ) : M.charge n H = mass (M.s n) (M.w n) := by
  unfold charge
  rw [filter_true_of_mem (fun i hi => M.sub n hi)]

theorem total (n : ℕ) : mass (M.s n) (M.w n) ≤ M.C := by
  have le := M.bound _ (M.face n) (n+1)
  have t := (single_le_sum (f := fun j => mass (M.s n ∩ M.s j) (M.w j))
    (fun _ _ => mass_nonneg _ _) (mem_range.mpr n.lt_succ_self)).trans le
  simpa using t

theorem bounded (n : ℕ) (A : Set ℕ) : 0 ≤ M.charge n A ∧ M.charge n A ≤ M.C :=
  ⟨mass_nonneg _ _,(mass_mono _ (filter_subset _ _)).trans (M.total n)⟩

theorem extract (hf : FullCover F) {ε : ℝ} (pe : 0 < ε)
    (h : ∀ N, ∃ n > N, ε < M.charge n A) : ContainsC0 F A := by
  obtain ⟨q,inc,gt⟩ := Nat.exists_strictMono_subsequence h
  let s := fun n => (M.s (q n)).filter (· ∈ A)
  have sub (n) : s n ⊆ M.s (q n) := filter_subset _ _
  apply (matrix_iff hf _).mpr
  refine ⟨s,fun n => M.w (q n),M.C,ε,M.pos,pe,
    fun i => hf.2 _ (M.face _) _ (sub i),
    fun i _ hi => (mem_filter.mp hi).2,gt,?_,?_⟩
  · exact fun i j lt x hx y hy => M.later _ _ (inc lt) x (sub _ hx) y (sub _ hy)
  · intro t ht n
    apply le_trans _ (M.bound t ht (q n))
    apply sum_le_sum_of_injOn q inc.injective.injOn
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (inc (mem_range.mp hi))
    · exact fun i _ => mass_mono _ (inter_subset_inter_left (sub i))
    · exact fun _ _ _ => mass_nonneg _ _

theorem charge_null (hf : FullCover F) (small : ¬ ContainsC0 F A) :
    NullSeq (fun n => M.charge n A) := by
  intro ε pe
  by_contra! h
  apply small
  refine M.extract hf pe fun N => ?_
  obtain ⟨n,hi,gt⟩ := h (N+1)
  rw [abs_of_nonneg (M.bounded n A).1] at gt
  exact ⟨n,hi,gt⟩

end TestMatrix

theorem intersection_matrix (hf : FullCover F) (A : Set ℕ) :
    ¬ ContainsC0 F A ↔ ∀ H : Set ℕ, ∀ M : TestMatrix F H, NullSeq (fun n => M.charge n A) := by
  refine ⟨fun small _ M => M.charge_null hf small,?_⟩
  intro all has
  obtain ⟨M⟩ := TestMatrix.of_copy hf has
  obtain ⟨N,le⟩ := all A M M.r M.low
  have b := (le_abs_self _).trans (le N le_rfl)
  change M.charge N A ≤ M.r at b
  rw [M.own] at b
  exact (M.big N).not_ge b

end
end InfiniteFamilies.Coordinate
