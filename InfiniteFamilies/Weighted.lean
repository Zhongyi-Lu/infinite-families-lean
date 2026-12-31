import InfiniteFamilies.Branches
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Card

/-!
For a strictly increasing sequence `s`, the first `s j` labels sit at depths
at most `j`. Label numbers identify individual copies of a node, so a split at
bit `j` leaves precisely `s j` shared labels. The root may have no label.
-/

namespace InfiniteFamilies

variable {s : ℕ → ℕ} {x y : Branch} {j : ℕ}

/-- First depth whose cumulative label count exceeds `k`. -/
def weightedDepth (hs : StrictMono s) (k : ℕ) : ℕ :=
  Nat.find (show ∃ n, k < s n from ⟨k + 1, (Nat.lt_succ_self k).trans_le (hs.id_le _)⟩)

theorem weightedDepth_le_iff (hs : StrictMono s) (k j : ℕ) :
    weightedDepth hs k ≤ j ↔ k < s j := by
  unfold weightedDepth
  rw [Nat.find_le_iff]
  exact ⟨fun ⟨n, hn, h⟩ => h.trans_le (hs.monotone hn), fun h => ⟨j, le_rfl, h⟩⟩

/-- Each depth is a possible first split, including depth zero. -/
theorem exists_first_diff (j : ℕ) :
    ∃ x y : Branch, (∀ i < j, x i = y i) ∧ x j ≠ y j := by
  refine ⟨fun _ => false, fun i => decide (i = j), ?_, by simp⟩
  intro i hi
  simp [hi.ne]

theorem first_diff_of_ne (hne : x ≠ y) :
    ∃ j, (∀ i < j, x i = y i) ∧ x j ≠ y j := by
  have h := Function.ne_iff.mp hne
  exact ⟨Nat.find h, fun _ hi => not_not.mp (Nat.find_min h hi), Nat.find_spec h⟩

/-- The number `k` identifies the copy and `node x (d k)` identifies its prefix. -/
def weightedPath (e : (ℕ × List Bool) ↪ ℕ) (d : ℕ → ℕ) (x : Branch) : Set ℕ :=
  Set.range fun k => e (k, node x (d k))

variable (e : (ℕ × List Bool) ↪ ℕ)

theorem weightedPath_injective_labels (d : ℕ → ℕ) (x : Branch) :
    Function.Injective (fun k => e (k, node x (d k))) :=
  fun _ _ h => congrArg Prod.fst (e.injective h)

theorem weightedPath_infinite (d : ℕ → ℕ) (x : Branch) : (weightedPath e d x).Infinite :=
  Set.infinite_range_of_injective (weightedPath_injective_labels e d x)

/-- At a split of depth j, the common labels are indexed by all samples at depths ≤ j.
This calculation does not require any monotonicity or finiteness assumption. -/
theorem sampled_inter_eq_image (d : ℕ → ℕ)
    (hbefore : ∀ i < j, x i = y i) (hdiff : x j ≠ y j) :
    weightedPath e d x ∩ weightedPath e d y =
      (fun k => e (k, node x (d k))) '' {k | d k ≤ j} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨k, rfl⟩, ⟨l, hl⟩⟩
    have hlk : l = k := congrArg Prod.fst (e.injective hl)
    subst l
    have heq : node y (d k) = node x (d k) :=
      congrArg Prod.snd (e.injective hl)
    unfold node at heq
    have hf := List.ofFn_injective heq
    have hd : d k ≤ j := le_of_not_gt fun h =>
      hdiff (congrFun hf ⟨j, h⟩).symm
    exact ⟨k, hd, rfl⟩
  · rintro _ ⟨k, hk, rfl⟩
    have hd : d k ≤ j := hk
    have heq : node x (d k) = node y (d k) := by
      unfold node
      apply congrArg List.ofFn
      funext i
      exact hbefore i.val (lt_of_lt_of_le i.isLt hd)
    exact ⟨⟨k, rfl⟩, ⟨k, congrArg (fun w => e (k, w)) heq.symm⟩⟩

/-- Almost disjointness needs finitely many samples in every bounded band of depths. -/
theorem weightedPath_family_iff (d : ℕ → ℕ) :
    IsFamily Set.univ (weightedPath e d) ↔ ∀ i, {k | d k ≤ i}.Finite := by
  constructor
  · intro hf i
    obtain ⟨x, y, hb, hd⟩ := exists_first_diff i
    have hp := hf.finiteInter x y (Function.ne_iff.mpr ⟨i, hd⟩)
    rw [sampled_inter_eq_image e d hb hd] at hp
    exact (Set.finite_image_iff (weightedPath_injective_labels e d x).injOn).mp hp
  · intro h
    refine ⟨fun _ => Set.subset_univ _, weightedPath_infinite e d, ?_⟩
    intro x y hne
    obtain ⟨i, hb, hd⟩ := first_diff_of_ne hne
    rw [sampled_inter_eq_image e d hb hd]
    exact (h i).image _

theorem weightedPath_inter_eq_image (hs : StrictMono s)
    (hbefore : ∀ i < j, x i = y i) (hdiff : x j ≠ y j) :
    weightedPath e (weightedDepth hs) x ∩ weightedPath e (weightedDepth hs) y =
      (fun k => e (k, node x (weightedDepth hs k))) '' (Finset.range (s j) : Set ℕ) := by
  rw [sampled_inter_eq_image e _ hbefore hdiff]
  have hset : {k | weightedDepth hs k ≤ j} = (Finset.range (s j) : Set ℕ) := by
    ext k
    exact (weightedDepth_le_iff hs k j).trans Finset.mem_range.symm
  rw [hset]

/-- Finiteness is explicit because `Set.ncard` also returns zero on infinite sets. -/
theorem weightedPath_inter (hs : StrictMono s)
    (hbefore : ∀ i < j, x i = y i) (hdiff : x j ≠ y j) :
    (weightedPath e (weightedDepth hs) x ∩ weightedPath e (weightedDepth hs) y).Finite ∧
    (weightedPath e (weightedDepth hs) x ∩ weightedPath e (weightedDepth hs) y).ncard = s j := by
  rw [weightedPath_inter_eq_image e hs hbefore hdiff]
  refine ⟨(Finset.finite_toSet _).image _, ?_⟩
  rw [Set.ncard_image_of_injective _ (weightedPath_injective_labels e _ x),
    Set.ncard_coe_finset, Finset.card_range]

theorem weightedPath_family (hs : StrictMono s) :
    IsFamily Set.univ (weightedPath e (weightedDepth hs)) := by
  refine ⟨fun _ => Set.subset_univ _, weightedPath_infinite e _, ?_⟩
  intro x y hne
  obtain ⟨_, hbefore, hdiff⟩ := first_diff_of_ne hne
  exact (weightedPath_inter e hs hbefore hdiff).1

/-- Each prescribed size occurs for two distinct members of the same family. -/
theorem weightedPath_realizes (hs : StrictMono s) (j : ℕ) :
    ∃ x y : Branch, x ≠ y ∧
      (weightedPath e (weightedDepth hs) x ∩ weightedPath e (weightedDepth hs) y).Finite ∧
      (weightedPath e (weightedDepth hs) x ∩ weightedPath e (weightedDepth hs) y).ncard = s j := by
  obtain ⟨x, y, hbefore, hdiff⟩ := exists_first_diff j
  exact ⟨x, y, Function.ne_iff.mpr ⟨j, hdiff⟩, weightedPath_inter e hs hbefore hdiff⟩

end InfiniteFamilies
