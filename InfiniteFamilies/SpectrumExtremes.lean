import InfiniteFamilies.TailSum
import InfiniteFamilies.HitProfiles
import InfiniteFamilies.TailBudgetBasic
import InfiniteFamilies.WidthLimits

/-!
The low-budget regime allows an entire free level on a separate infinite
set. At the opposite extreme, skipping every intermediate budget makes
the size condition automatic on all maximal supports.
-/

namespace InfiniteFamilies

/-- Even labels carry the whole prescribed budget, including any initial
singleton failures. Odd labels supply a complete layer at the size bound. -/
theorem exists_low_spectrum_example {v : ℕ → ℕ} {d : ℕ}
    (hv : Monotone v) (pos : ∀ i, 0 < v i) (lo : ∀ i, v i ≤ d+1) :
    ∃ K, TracePresentation Set.univ K ∧ BudgetMatches (failureEdges K) v ∧
      (∀ s ∈ K, s.ncard ≤ d) ∧ ∃ U : Set ℕ, U.Infinite ∧
      ∀ t : Finset ℕ, (t : Set ℕ) ⊆ U → t.card ≤ d → (t : Set ℕ) ∈ K := by
  let g (j : ℕ) := if j % 2 = 0 then v (j / 2) - 1 else d
  let a : ℕ ↪ ℕ := ⟨fun i => 2*i,fun i j h => by change 2*i = 2*j at h; omega⟩
  have law : OrderedHits (failureEdges (capacityFamily g)) v a := by
    intro D k
    rw [failureEdges, hits_capacity_edges_iff]
    constructor
    · intro h i le
      apply h
      change g (2*i) < k
      have hpos := pos i
      simp only [g, Nat.mul_mod_right, ite_true, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      omega
    intro h j lt
    unfold g at lt
    split at lt
    · have key := h (j / 2) (by omega)
      rwa [show a (j / 2) = j from by change 2*(j / 2) = j; omega] at key
    · obtain ⟨_,⟨i,rfl⟩,free⟩ :=
        (Set.infinite_range_of_injective a.injective).exists_notMem_finset D
      exact (free (h i ((lo i).trans lt))).elim
  refine ⟨capacityFamily g,capacityFamily_presentation g,law.budget hv,?_,?_⟩
  · intro s hs
    obtain ⟨t,rfl⟩ := ((capacityFamily_properties g).2.1 s hs).exists_finset_coe
    rw [Set.ncard_coe_finset]
    rcases t.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · simp
    have h := hs t Set.Subset.rfl i hi
    have hlow := lo (i / 2)
    unfold g at h
    split at h <;> omega
  let b (i : ℕ) := 2*i+1
  have inj : Function.Injective b := by
    intro i j h
    unfold b at h
    omega
  refine ⟨Set.range b,Set.infinite_range_of_injective inj,?_⟩
  intro t sub card
  apply (capacityFamily_finset _ _).mpr
  intro i hi
  obtain ⟨j,rfl⟩ := sub hi
  rwa [show g (b j) = d from ite_eq_right (show b j % 2 ≠ 0 by unfold b; omega)]

/-- A jump from singleton failures to costs above d+1 forces every old
maximal face to have size at least d+1. The jump may occur at budget zero. -/
theorem no_small_maxima_of_gap {K : Set (Set ℕ)} {v : ℕ → ℕ} {d : ℕ}
    (hp : TracePresentation Set.univ K) (cost : BudgetMatches (failureEdges K) v)
    (hi : ∃ r, d+1 < v r) (gap : ¬ ∃ r, 2 ≤ v r ∧ v r ≤ d+1) :
    maximalPatterns K ⊆ largeMaximalPatterns K (d+1) := by
  classical
  obtain ⟨_,fin,down,_,_⟩ := (tracePresentation_iff _ _).mp hp
  have ex : ¬ ∀ D : Finset ℕ, D.card ≤ Nat.find hi → ¬ Hits (failureEdges K (d+1)) D :=
    fun h => (Nat.find_spec hi).not_ge ((cost _ _).mp h)
  push Not at ex
  obtain ⟨D,card,hit⟩ := ex
  -- Every point of a first successful deletion is a missing singleton.
  have dis (s : Finset ℕ) (hs : (s : Set ℕ) ∈ K) : Disjoint s D := by
    apply Finset.disjoint_left.mpr
    intro x hx dx
    have lt := (Finset.card_erase_lt_of_mem dx).trans_le card
    have low : v (D.erase x).card ≤ 1 := by
      by_contra! high
      exact gap ⟨_,high,le_of_not_gt (Nat.find_min hi lt)⟩
    obtain ⟨t,small,free,bad⟩ := not_hits_minimalEdges_iff.mp
      ((cost _ _).mpr low (D.erase x) le_rfl)
    have nd : ¬ Disjoint t D := fun h =>
      (not_hits_minimalEdges_iff.mpr ⟨t,small.trans (by omega),h,bad⟩) hit
    obtain ⟨i,ht,hd⟩ := Finset.not_disjoint_iff.mp nd
    have eq : i = x := by
      by_contra ne
      exact Finset.disjoint_left.mp free ht (Finset.mem_erase.mpr ⟨ne,hd⟩)
    apply bad
    refine down _ hs _ fun j hj => ?_
    rwa [Finset.card_le_one.mp small j hj i ht,eq]
  intro b hb
  refine ⟨hb,?_⟩
  obtain ⟨s,eq⟩ := (fin _ hb.1).exists_finset_coe
  rw [← eq, Set.ncard_coe_finset]
  by_contra! small
  obtain ⟨i,_,free⟩ := Set.infinite_univ.exists_notMem_finset (s ∪ D)
  simp only [Finset.mem_union,not_or] at free
  have old : (s : Set ℕ) ∈ K := eq.symm ▸ hb.1
  have ext : (↑(insert i s) : Set ℕ) ∈ K := by
    by_contra bad
    apply (not_hits_minimalEdges_iff.mpr ⟨insert i s,?_,?_,bad⟩) hit
    · rw [Finset.card_insert_of_notMem free.1]
      omega
    · exact Finset.disjoint_insert_left.mpr ⟨free.2,dis s old⟩
  have sub : {j | b j = true} ⊆ (↑(insert i s) : Set ℕ) := by
    rw [← eq]
    exact Finset.coe_subset.mpr (Finset.subset_insert _ _)
  have mem := hb.2 _ ext sub (Finset.mem_insert_self _ _)
  rw [← eq] at mem
  exact free.1 mem

end InfiniteFamilies
