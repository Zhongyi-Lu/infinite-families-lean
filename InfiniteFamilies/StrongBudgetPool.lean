import InfiniteFamilies.PaddedStrong
import InfiniteFamilies.MatchShield

/-!
Protect both cofinite limit operations and the full budget during padding.
For an unbounded curve, finite windows alone suffice for the cost. For a
bounded curve we thin the pool so that late nonfaces of the largest size
remain completely outside it.
-/

namespace InfiniteFamilies

variable {K : Set (Set ℕ)} {v : ℕ → ℕ} {P : Set ℕ}

/-- Use points of the given pool as separators. After each separator
choose a late block, then go far enough inside the pool for the next one. -/
private theorem thin_around_blocks (inf : P.Infinite) (T : ℕ → Finset ℕ)
    (late : ∀ j, ∀ i ∈ T j, j < i) :
    ∃ Q ⊆ P, Q.Infinite ∧ ∀ D : Finset ℕ, ∃ j, Disjoint (T j) D ∧ ∀ i ∈ T j, i ∉ Q := by
  choose step mem high using fun j => inf.exists_gt (max j ((T j).sup id))
  obtain ⟨a, ha⟩ := inf.nonempty
  let b (n : ℕ) := step^[n] a
  have next (n : ℕ) : b (n+1) = step (b n) := Function.iterate_succ_apply' step n a
  have inc : StrictMono b := strictMono_nat_of_lt_succ fun j => by
    rw [next]
    exact (le_max_left _ _).trans_lt (high _)
  refine ⟨Set.range b, ?_, Set.infinite_range_of_injective inc.injective, ?_⟩
  · rintro _ ⟨j, rfl⟩
    cases j with
    | zero => exact ha
    | succ j => rw [next]; exact mem _
  intro D
  obtain ⟨n, bound⟩ := D.finite_toSet.exists_le
  refine ⟨b n, Finset.disjoint_left.mpr (fun i hi hd =>
    (late _ i hi).not_ge ((bound i hd).trans (inc.id_le n))), ?_⟩
  rintro _ hi ⟨j, rfl⟩
  have hi' : b j < b (n+1) := by
    rw [next]
    exact ((Finset.le_sup (f := id) hi).trans (le_max_right _ _)).trans_lt (high _)
  exact (late _ _ hi).not_ge (inc.monotone (Nat.le_of_lt_succ (inc.lt_iff_lt.mp hi')))

private theorem protect_padding_cost (hp : TracePresentation Set.univ K)
    (hv : BudgetMatches (failureEdges K) v) (inf : P.Infinite) :
    ∃ Q ⊆ P, ∃ g : ℕ → ℕ, Q.Infinite ∧ ∀ H : Set (Set ℕ),
      TracePresentation Set.univ H →
      (∀ t ∈ H, ∃ s ∈ K, ∀ i ∈ t, i ∉ Q → i ∈ s) →
      WindowAgreement K H g → ∀ u, BudgetMatches (failureEdges H) u → u ≤ v := by
  have mono := (hv.monotone_pos hp).1
  by_cases bd : ∃ M, ∀ i, v i ≤ M
  · obtain ⟨M, hM⟩ := bd
    have bounded : BddAbove (Set.range v) := ⟨M, by rintro _ ⟨i, rfl⟩; exact hM i⟩
    obtain ⟨m, hm⟩ := Nat.sSup_mem (Set.range_nonempty v) bounded
    have top (i) : v i ≤ v m := hm.symm ▸ le_csSup bounded (Set.mem_range_self i)
    have flat (j) (hj : m ≤ j) : v j = v m := le_antisymm (top j) (mono hj)
    obtain ⟨b, T, inc, blocks⟩ := separated_nonfaces hp hv le_rfl flat
    obtain ⟨Q, sub, infQ, safe⟩ := thin_around_blocks inf T fun j i hi =>
      (inc.id_le j).trans_lt ((blocks j).2.2 i hi).1
    choose d witness using exists_window_witness hp hv le_rfl
    refine ⟨Q, sub, fun _ => (Finset.range m).sup d, infQ,
      fun H hh outside agree u hu => ?_⟩
    apply (budgetMatches_le_iff_avoid hh hu v).mpr
    intro r D hd
    rcases lt_or_ge r m with early | late
    · obtain ⟨t, size, near, bad, dis⟩ := witness r D hd
      have le : d r ≤ (Finset.range m).sup d := Finset.le_sup (Finset.mem_range.mpr early)
      exact ⟨t, size.le, fun h => bad ((agree t fun i hi => (near i hi).trans_le le).mp h), dis⟩
    obtain ⟨j, dis, free⟩ := safe D
    refine ⟨T j, ((blocks j).1.trans (flat r late).symm).le, ?_, dis⟩
    intro h
    obtain ⟨s, hs, pass⟩ := outside _ h
    exact (blocks j).2.1 (((tracePresentation_iff _ _).mp hp).2.2.1 _ hs _
      (fun i hi => pass i hi (free i hi)))
  obtain ⟨g, guard⟩ := exists_budget_window hp hv le_rfl mono bd
  exact ⟨P, Set.Subset.rfl, g, inf, fun H hh _ => guard H hh⟩

/-- One infinite pool and one size-dependent observation window protect
the local cost, tail links and strong limit for every eligible extension. -/
theorem exists_strong_budget_pool (hp : TracePresentation Set.univ K)
    (hv : BudgetMatches (failureEdges K) v) :
    ∃ P : Set ℕ, ∃ g : ℕ → ℕ, P.Infinite ∧
      ∀ H : Set (Set ℕ), TracePresentation Set.univ H → K ⊆ H →
      (∀ n : ℕ, ∃ M : ℕ, ∀ t ∈ H, M ≤ t.ncard →
        ∃ s ∈ K, ∀ i ∈ t, (i < n ∨ i ∉ P) → i ∈ s) →
      (∀ t ∈ H, ∃ s ∈ K, ∀ i ∈ t, i ∉ P → i ∈ s) →
      WindowAgreement K H g →
      tailLinks H ⊆ tailLinks K ∧ strongOmega H ⊆ strongOmega K ∧
        BudgetMatches (failureEdges H) v := by
  obtain ⟨P, inf, keep⟩ := exists_strong_padding_pool hp
  obtain ⟨Q, sub, g, infQ, protect⟩ := protect_padding_cost hp hv inf
  refine ⟨Q, g, infQ, fun H hh base late outside agree => ?_⟩
  obtain ⟨tl, so⟩ := keep H hh fun n => by
    obtain ⟨M, step⟩ := late n
    refine ⟨M, fun t ht large => ?_⟩
    obtain ⟨s, hs, pass⟩ := step t ht large
    exact ⟨s, hs, fun i hi allowed =>
      pass i hi (allowed.imp_right fun free hq => free (sub hq))⟩
  obtain ⟨u, hu, _⟩ := exists_unique_failure_budget hh
  have eq := le_antisymm (protect H hh outside agree u hu)
    (failure_budget_mono hp hh hv hu base)
  exact ⟨tl, so, eq ▸ hu⟩

end InfiniteFamilies
