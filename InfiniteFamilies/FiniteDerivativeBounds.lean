import InfiniteFamilies.DeltaRoot
import Mathlib.Topology.DerivedSet

/-!
Finite Cantor–Bendixson derivatives of sets of binary sequences.
A derived point with finite support has a strict extension agreeing
on any finite set. Conversely, arbitrarily chosen additions from an
infinite pool furnish lower bounds on the derivative rank.
-/

namespace InfiniteFamilies

variable {Y : Set Branch} {b : Branch}

/-- The new point can be forced to lie outside any fixed finite set. -/
theorem derivedSet_strict_extension (hb : b ∈ derivedSet Y)
    (fb : {i | b i = true}.Finite) {F : Set ℕ} (ff : F.Finite) :
    ∃ a ∈ Y, {i | b i = true} ⊆ {i | a i = true} ∧
      {i | b i = true} \ F ⊂ {i | a i = true} \ F ∧ ∀ i ∈ F, a i = b i := by
  rw [mem_derivedSet, accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt] at hb
  obtain ⟨a, ⟨ha,ne⟩, ag⟩ := closure_iff_finite_agreement.mp hb _ (fb.union ff)
  have inc : {i | b i = true} ⊆ {i | a i = true} :=
    fun i hi => (ag i (.inl hi)).trans hi
  refine ⟨a, ha, inc, ⟨fun _ h => ⟨inc h.1,h.2⟩, ?_⟩, fun i hi => ag i (.inr hi)⟩
  intro sub
  apply ne
  funext i
  by_cases hi : i ∈ F
  · exact ag i (.inr hi)
  exact Bool.eq_iff_iff.mpr ⟨fun h => (sub ⟨h,hi⟩).1,fun h => inc h⟩

/-- An n-fold derived point extends in the original compact space
by at least n coordinates. No hereditary assumption is needed. -/
theorem iterated_derivedSet_large_superset (hc : IsClosed Y)
    (finite : ∀ x ∈ Y, {i | x i = true}.Finite)
    (n : ℕ) (hb : b ∈ derivedSet^[n] Y) :
    ∃ a ∈ Y, {i | b i = true} ⊆ {i | a i = true} ∧
      {i | b i = true}.ncard + n ≤ {i | a i = true}.ncard := by
  have sub (k : ℕ) : derivedSet^[k] Y ⊆ Y := by
    induction k with
    | zero => exact Set.Subset.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (derivedSet_mono _ _ ih).trans ((isClosed_iff_derivedSet_subset _).mp hc)
  induction n generalizing b with
  | zero => exact ⟨b,hb,Set.Subset.rfl,le_rfl⟩
  | succ n ih =>
    have fb := finite b (sub _ hb)
    rw [Function.iterate_succ_apply'] at hb
    obtain ⟨x,hx,inc,lt,_⟩ := derivedSet_strict_extension hb fb Set.finite_empty
    rw [Set.sdiff_empty, Set.sdiff_empty] at lt
    have sz := Set.ncard_lt_ncard lt (finite x (sub _ hx))
    obtain ⟨a,ha,more,bd⟩ := ih hx
    exact ⟨a,ha,inc.trans more,by omega⟩

/-- A finite base admitting all extensions by at most n points from
an infinite pool belongs to the nth derivative. -/
theorem iterated_derivedSet_of_pool {P B : Set ℕ} (inf : P.Infinite) (fin : B.Finite)
    (n : ℕ) (all : ∀ t : Finset ℕ, (t : Set ℕ) ⊆ P → t.card ≤ n →
      (B ∪ (t : Set ℕ)).boolIndicator ∈ Y) :
    B.boolIndicator ∈ derivedSet^[n] Y := by
  induction n generalizing B with
  | zero => simpa using all ∅ (by simp) le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', mem_derivedSet, accPt_principal_iff_clusterPt,
      ← mem_closure_iff_clusterPt]
    apply closure_iff_finite_agreement.mpr
    intro D hD
    obtain ⟨i,hi,fresh⟩ := inf.exists_notMem_finite (fin.union hD)
    refine ⟨(insert i B).boolIndicator, ⟨ih (fin.insert i) ?_,?_⟩,?_⟩
    · intro t sub size
      have eq : insert i B ∪ (t : Set ℕ) = B ∪ (↑(insert i t) : Set ℕ) := by
        ext j
        simp only [Set.mem_union, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_insert]
        tauto
      rw [eq]
      apply all _ _ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ size))
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | mem
      · exact hi
      exact sub mem
    · intro same
      rw [Set.mem_singleton_iff] at same
      have hit := (Set.mem_iff_boolIndicator (insert i B) i).mp (Set.mem_insert _ _)
      rw [same] at hit
      exact fresh (.inl ((Set.mem_iff_boolIndicator _ _).mpr hit))
    · intro j hj
      have ne : j ≠ i := fun eq => fresh (.inr (eq ▸ hj))
      exact Bool.eq_iff_iff.mpr (by simp only [← Set.mem_iff_boolIndicator,Set.mem_insert_iff,
        or_iff_right ne])

end InfiniteFamilies
