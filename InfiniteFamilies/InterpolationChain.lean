import InfiniteFamilies.TailWitness

/-!
Finite interpolation of nonface thresholds. At stage r, add only nonfaces
of size u r, stopping when the transversal number first exceeds r. Later
stages cannot introduce any edge shorter than u r, so the old hitting set
still meets all edges below that threshold. One finite window suffices
for the resulting edges and all the chosen hitting sets.
-/

namespace InfiniteFamilies

/-- Retain the old edges and add a minimal batch of new edges that defeats
every transversal of size at most r. Removing one edge restores a transversal,
which can then be extended by one point of that edge. -/
private theorem interpolation_step {r : ℕ} {E C : Finset (Finset ℕ)}
    {D : Finset ℕ} (hd : D.card ≤ r) (hit : Hits E D)
    (positive : ∀ e ∈ C, e.Nonempty)
    (avoid : ∀ A : Finset ℕ, A.card ≤ r → ∃ e ∈ C, Disjoint e A) :
    ∃ (B : Finset (Finset ℕ)) (D' : Finset ℕ), B ⊆ C ∧
      (∀ A : Finset ℕ, A.card ≤ r → ∃ e ∈ E ∪ B, Disjoint e A) ∧
      D'.card ≤ r + 1 ∧ Hits (↑(E ∪ B) : Set (Finset ℕ)) D' := by
  classical
  let P (B : Finset (Finset ℕ)) :=
    ∀ A : Finset ℕ, A.card ≤ r → ∃ e ∈ E ∪ B, Disjoint e A
  have ex : (C.powerset.filter P).Nonempty := by
    refine ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), ?_⟩⟩
    intro A ha
    obtain ⟨e, he, dis⟩ := avoid A ha
    exact ⟨e, Finset.mem_union_right _ he, dis⟩
  obtain ⟨B, hB, hmin⟩ := Finset.exists_minimal ex
  obtain ⟨sub, good⟩ := Finset.mem_filter.mp hB
  have bc := Finset.mem_powerset.mp sub
  obtain ⟨e, he, dis⟩ := good D hd
  have eb := (Finset.mem_union.mp he).resolve_left (fun he' => hit e he' dis)
  obtain ⟨x, hx⟩ := positive e (bc eb)
  have fails : ¬ P (B.erase e) := by
    intro h
    have le := Finset.erase_subset e B
    have rev := hmin (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (le.trans bc), h⟩) le
    exact Finset.notMem_erase e B (rev eb)
  unfold P at fails
  push Not at fails
  obtain ⟨A, ha, covers⟩ := fails
  refine ⟨B, insert x A, bc, good, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ha), ?_⟩
  intro t ht dis'
  by_cases hte : t = e
  · subst t
    exact Finset.disjoint_left.mp dis' hx (Finset.mem_insert_self _ _)
  · refine covers t ?_ (dis'.mono_right (Finset.subset_insert _ _))
    rcases Finset.mem_union.mp ht with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hte, h⟩)

variable {K : Set (Set ℕ)} {v u : ℕ → ℕ}

/-- At the current endpoint D hits every edge, even if its size equals the
current threshold. Earlier witnesses only need to hit shorter edges. -/
private theorem interpolation_stages (hp : TracePresentation Set.univ K)
    (hv : BudgetMatches (failureEdges K) v) (hle : v ≤ u) (hu : Monotone u) (R : ℕ) :
    ∃ (E : Finset (Finset ℕ)) (D : ℕ → Finset ℕ),
      (∀ e ∈ E, (e : Set ℕ) ∉ K ∧ e.card ≤ u R) ∧
      (∀ r < R, ∀ A : Finset ℕ, A.card ≤ r → ∃ e ∈ E, e.card ≤ u r ∧ Disjoint e A) ∧
      (∀ r ≤ R, (D r).card ≤ r ∧ ∀ e ∈ E, r = R ∨ e.card < u r → ¬ Disjoint e (D r)) := by
  classical
  induction R with
  | zero => exact ⟨∅, fun _ => ∅, by simp⟩
  | succ R ih =>
    obtain ⟨E, D, old, survive, cuts⟩ := ih
    obtain ⟨d, window⟩ := exists_window_witness hp hv hle R
    let C := (Finset.range d).powerset.filter
      (fun t : Finset ℕ => t.card = u R ∧ (t : Set ℕ) ∉ K)
    have spec (e) (he : e ∈ C) : e.card = u R ∧ (e : Set ℕ) ∉ K :=
      (Finset.mem_filter.mp he).2
    have pos (e) (he : e ∈ C) : e.Nonempty := by
      rw [← Finset.card_pos, (spec e he).1]
      exact ((hv.monotone_pos hp).2 R).trans_le (hle R)
    have avoid (A : Finset ℕ) (ha : A.card ≤ R) : ∃ e ∈ C, Disjoint e A := by
      obtain ⟨e, size, near, bad, dis⟩ := window A ha
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (fun i hi => Finset.mem_range.mpr (near i hi)), size, bad⟩, dis⟩
    have hit : Hits E (D R) := fun e he => (cuts R le_rfl).2 e he (Or.inl rfl)
    obtain ⟨B, D', bc, survive', size, hit'⟩ :=
      interpolation_step (cuts R le_rfl).1 hit pos avoid
    refine ⟨E ∪ B, fun r => if r ≤ R then D r else D', ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_union.mp he with h | h
      · exact ⟨(old e h).1, (old e h).2.trans (hu (Nat.le_succ R))⟩
      · exact ⟨(spec e (bc h)).2, (spec e (bc h)).1.le.trans (hu (Nat.le_succ R))⟩
    · intro r hr A ha
      rcases (Nat.lt_succ_iff.mp hr).eq_or_lt with h | h
      · subst r
        obtain ⟨e, he, dis⟩ := survive' A ha
        rcases Finset.mem_union.mp he with he' | he'
        · exact ⟨e, he, (old e he').2, dis⟩
        · exact ⟨e, he, (spec e (bc he')).1.le, dis⟩
      · obtain ⟨e, he, hsize, dis⟩ := survive r h A ha
        exact ⟨e, Finset.mem_union_left _ he, hsize, dis⟩
    · intro r hr
      dsimp only
      split
      next h =>
        refine ⟨(cuts r h).1, fun e he hor => ?_⟩
        have hlt := hor.resolve_left (by omega)
        rcases Finset.mem_union.mp he with hE | hB
        · exact (cuts r h).2 e hE (Or.inr hlt)
        · exact ((spec e (bc hB)).1.ge.not_gt (hlt.trans_le (hu h))).elim
      next h =>
        have eq : r = R+1 := by omega
        subst r
        exact ⟨size, fun e he _ => hit' e he⟩

/-- A common finite window for a chain of protected nonfaces and the
deletions used to raise the local costs up to prescribed thresholds. -/
theorem exists_interpolation_chain (hp : TracePresentation Set.univ K)
    (hv : BudgetMatches (failureEdges K) v) (hle : v ≤ u) (hu : Monotone u) (R : ℕ) :
    ∃ (d : ℕ) (E : Finset (Finset ℕ)) (D : ℕ → Finset ℕ),
      (∀ e ∈ E, (e : Set ℕ) ∉ K ∧ ∀ i ∈ e, i < d) ∧
      (∀ r < R, ∀ A : Finset ℕ, A.card ≤ r → ∃ e ∈ E, e.card ≤ u r ∧ Disjoint e A) ∧
      (∀ r ≤ R, (D r).card ≤ r ∧ (∀ i ∈ D r, i < d) ∧
        ∀ e ∈ E, e.card < u r → ¬ Disjoint e (D r)) := by
  obtain ⟨E, D, old, survive, cuts⟩ := interpolation_stages hp hv hle hu R
  let W := E.biUnion id ∪ (Finset.range (R+1)).biUnion D
  obtain ⟨m, bound⟩ := W.finite_toSet.exists_le
  refine ⟨m+1, E, D, fun e he => ⟨(old e he).1, ?_⟩, survive, fun r hr =>
    ⟨(cuts r hr).1, ?_, fun e he h => (cuts r hr).2 e he (Or.inr h)⟩⟩
  · exact fun i hi => Nat.lt_succ_of_le (bound i
      (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, he, hi⟩)))
  · exact fun i hi => Nat.lt_succ_of_le (bound i
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_le hr), hi⟩)))

end InfiniteFamilies
