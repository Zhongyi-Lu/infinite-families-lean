import InfiniteFamilies.Coordinates
import InfiniteFamilies.Weighted
import Mathlib.Data.Nat.Pairing

/-! Separate label sets according to the first departure from a fixed branch. -/

namespace InfiniteFamilies

private def forkAt (z x : Branch) (n : ℕ) : Prop :=
  (∀ i < n, x i = z i) ∧ x n ≠ z n

private theorem fork_clopen (z : Branch) (n : ℕ) : IsClopen {x | forkAt z x n} := by
  have eq : {x | forkAt z x n} = (levelWord n ⁻¹' {levelWord n z}) ∩
      ((fun x : Branch => x n) ⁻¹' {z n})ᶜ :=
    Set.ext fun _ => and_congr_left' levelWord_eq_iff.symm
  rw [eq]
  exact ((isClopen_discrete _).preimage (continuous_levelWord n)).inter
    ((isClopen_discrete _).preimage (continuous_apply n)).compl

private theorem fork_unique {z x : Branch} {n m : ℕ} (hn : forkAt z x n) (hm : forkAt z x m) :
    n = m :=
  le_antisymm (le_of_not_gt fun h => hm.2 (hn.1 m h)) (le_of_not_gt fun h => hn.2 (hm.1 n h))

/- On a binary tree, the first departure index determines which child is taken.
Thus sharing a node outside z is equivalent to departing at the same index. -/
private theorem shared_fork (z x y : Branch) :
    ¬ Disjoint (offPath z x) (offPath z y) ↔ ∃ n, forkAt z x n ∧ forkAt z y n := by
  rw [Set.not_disjoint_iff]
  constructor
  · rintro ⟨_, ⟨⟨m, rfl⟩, hz⟩, hy⟩
    have he := mem_cylinder_iff.mp ((label_mem_path_iff treeIndex _ y).mp hy.1)
    rw [length_node] at he
    have agree : ∀ i < m, y i = x i := levelWord_eq_iff.mp (List.ofFn_injective he)
    have hne : x ≠ z := fun eq => hz ⟨m, by rw [eq]⟩
    obtain ⟨n, hbefore, hdiff⟩ := first_diff_of_ne hne
    have hnm : n < m := by
      by_contra! h
      apply hz
      refine ⟨m, congrArg treeIndex ?_⟩
      exact congrArg List.ofFn (levelWord_eq_iff.mpr fun i hi => (hbefore i (hi.trans_le h)).symm)
    exact ⟨n, ⟨hbefore, hdiff⟩, fun i hi => (agree i (hi.trans hnm)).trans (hbefore i hi),
      fun h => hdiff ((agree n hnm).symm.trans h)⟩
  · rintro ⟨n, hx, hy⟩
    have eq : node y (n + 1) = node x (n + 1) := by
      apply congrArg List.ofFn
      apply levelWord_eq_iff.mpr
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact (hy.1 i h).trans (hx.1 i h).symm
      · exact (by decide : ∀ a b c : Bool, a ≠ c → b ≠ c → a = b) _ _ _ hy.2 hx.2
    have hz : treeIndex (node x (n + 1)) ∉ path treeIndex z := by
      intro h
      have he := mem_cylinder_iff.mp ((label_mem_path_iff treeIndex _ z).mp h)
      rw [length_node] at he
      exact hx.2 (congrFun (List.ofFn_injective he) ⟨n, Nat.lt_succ_self n⟩).symm
    exact ⟨_, ⟨⟨n + 1, rfl⟩, hz⟩, ⟨n + 1, congrArg treeIndex eq⟩, hz⟩

/-- Tag each label by the cell in which it occurs. The distinguished branch
receives no labels. Within one cell this operation preserves intersections
up to an injective relabelling, while different cells use disjoint labels. -/
theorem exists_cell_tags (z : Branch) (P : Branch → Set ℕ) (hc : ClopenTests P) :
    ∃ Q : Branch → Set ℕ, ClopenTests Q ∧ Q z = ∅ ∧ ∀ x y,
      (Disjoint (offPath z x) (offPath z y) → Q x ∩ Q y = ∅) ∧
      (¬ Disjoint (offPath z x) (offPath z y) → (P x ∩ P y).Finite →
        (Q x ∩ Q y).Finite ∧ (Q x ∩ Q y).ncard = (P x ∩ P y).ncard) := by
  let Q (x : Branch) : Set ℕ :=
    {i | forkAt z x (Nat.unpair i).1 ∧ (Nat.unpair i).2 ∈ P x}
  have cell (x : Branch) (n : ℕ) (hx : forkAt z x n) : Q x = Nat.pair n '' P x := by
    ext i
    constructor
    · rintro ⟨hf, hi⟩
      exact ⟨_, hi, by rw [fork_unique hx hf, Nat.pair_unpair]⟩
    · rintro ⟨j, hj, rfl⟩
      simpa only [Q, Set.mem_ofPred_eq, Nat.unpair_pair] using And.intro hx hj
  refine ⟨Q, fun i => (fork_clopen z (Nat.unpair i).1).inter (hc (Nat.unpair i).2),
    Set.eq_empty_iff_forall_notMem.mpr fun _ h => h.1.2 rfl, fun x y => ⟨?_, ?_⟩⟩
  · intro h
    exact Set.eq_empty_iff_forall_notMem.mpr fun _ hi =>
      (shared_fork z x y).mpr ⟨_, hi.1.1, hi.2.1⟩ h
  · intro h fin
    obtain ⟨n, hx, hy⟩ := (shared_fork z x y).mp h
    have inj : Function.Injective (Nat.pair n) := fun _ _ he => (Nat.pair_eq_pair.mp he).2
    rw [cell x n hx, cell y n hy, ← Set.image_inter inj]
    exact ⟨fin.image _, Set.ncard_image_of_injective _ inj⟩

end InfiniteFamilies
