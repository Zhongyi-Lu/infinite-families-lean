import InfiniteFamilies.Branches
import Mathlib.Data.Set.Card

/-! Exact common prefixes of two branches, including the empty word. -/

namespace InfiniteFamilies

variable (e : List Bool ↪ ℕ) {x y : Branch} {j : ℕ}

/-- If the first differing bit has index `j`, exactly the depths `0, …, j` coincide. -/
theorem path_inter_eq_image (hbefore : ∀ i < j, x i = y i) (hdiff : x j ≠ y j) :
    path e x ∩ path e y =
      (fun n => e (node x n)) '' (Finset.range (j + 1) : Set ℕ) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨n, rfl⟩, ⟨m, hm⟩⟩
    have heq : node y m = node x n := e.injective hm
    have hmn : m = n := by simpa only [length_node] using congrArg List.length heq
    subst m
    unfold node at heq
    have hf := List.ofFn_injective heq
    have hn : n ≤ j := le_of_not_gt fun h => hdiff (congrFun hf ⟨j, h⟩).symm
    exact ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), rfl⟩
  · rintro _ ⟨n, hn, rfl⟩
    have hnj : n ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have heq : node x n = node y n := by
      unfold node
      apply congrArg List.ofFn
      funext i
      exact hbefore i.val (lt_of_lt_of_le i.isLt hnj)
    exact ⟨⟨n, rfl⟩, ⟨n, congrArg e heq.symm⟩⟩

/-- The empty word accounts for the extra node in the cardinality. -/
theorem path_inter_ncard (hbefore : ∀ i < j, x i = y i) (hdiff : x j ≠ y j) :
    (path e x ∩ path e y).ncard = j + 1 := by
  have hinj : Function.Injective (fun n => e (node x n)) := by
    intro m n h
    simpa only [length_node] using congrArg List.length (e.injective h)
  rw [path_inter_eq_image e hbefore hdiff, Set.ncard_image_of_injective _ hinj,
    Set.ncard_coe_finset, Finset.card_range]

/-- Branches that split immediately have only the root in common. -/
theorem path_inter_eq_root (hdiff : x 0 ≠ y 0) :
    path e x ∩ path e y = {e []} := by
  rw [path_inter_eq_image e (fun i hi => (Nat.not_lt_zero i hi).elim) hdiff]
  simp [node]

end InfiniteFamilies
