import InfiniteFamilies.TailInverse
import InfiniteFamilies.TailWitness

/-!
Protecting bounded budgets while adding arbitrarily large faces. Keep
one disjoint sequence of nonfaces of the eventual maximum cost. Gaps
between successive blocks supply infinitely many safe labels. When the
cost is at least two, a finite face cannot meet any sufficiently late
block, so even all sufficiently late single-label extensions are safe.
-/

namespace InfiniteFamilies

variable {L : Set (Set ℕ)} {v w : ℕ → ℕ}

/-- A matching of size-p nonfaces with a reserved label between successive
edges. Every finite deletion misses an entire edge. -/
theorem separated_nonfaces (hp : TracePresentation Set.univ L)
    (hv : BudgetMatches (failureEdges L) v) (hle : v ≤ w)
    {m : ℕ} (plateau : ∀ j ≥ m, w j = w m) :
    ∃ (b : ℕ → ℕ) (T : ℕ → Finset ℕ), StrictMono b ∧ ∀ j, (T j).card = w m ∧
      (T j : Set ℕ) ∉ L ∧ (∀ i ∈ T j, b j < i ∧ i < b (j+1)) := by
  have pick (d : ℕ) : ∃ t : Finset ℕ, t.card = w m ∧ (t : Set ℕ) ∉ L ∧
      ∀ i ∈ t, d < i := by
    let r := max m (d+1)
    obtain ⟨_, window⟩ := exists_window_witness hp hv hle r
    obtain ⟨t, ht, _, bad, dis⟩ := window (Finset.range (d+1))
      (by rw [Finset.card_range]; exact le_max_right _ _)
    refine ⟨t, ht.trans (plateau r (le_max_left _ _)), bad, fun i hi => ?_⟩
    exact lt_of_not_ge fun le =>
      Finset.disjoint_left.mp dis hi (Finset.mem_range.mpr (Nat.lt_succ_of_le le))
  choose t size bad late using pick
  let step (d : ℕ) := max d ((t d).sup id) + 1
  let b (n : ℕ) := step^[n] 0
  have next (j : ℕ) : b (j+1) = max (b j) ((t (b j)).sup id) + 1 :=
    Function.iterate_succ_apply' step j 0
  refine ⟨b, fun j => t (b j), strictMono_nat_of_lt_succ ?_, fun j =>
    ⟨size _, bad _, fun i hi => ⟨late _ _ hi, ?_⟩⟩⟩
  · intro j
    rw [next]
    exact Nat.lt_succ_of_le (le_max_left _ _)
  · rw [next]
    exact Nat.lt_succ_of_le ((Finset.le_sup (f := id) hi).trans (le_max_right _ _))

/-- The independence family of separated edges permits unbounded
single-label extensions, and cofinally all extensions for edges of size
at least two. -/
private theorem safe_insertions {b : ℕ → ℕ} {T : ℕ → Finset ℕ} (inc : StrictMono b)
    (gap : ∀ j, ∀ i ∈ T j, b j < i ∧ i < b (j+1))
    {A : Set ℕ} (safe : ∀ j, ¬ (T j : Set ℕ) ⊆ A) (hf : A.Finite) :
    (∀ n : ℕ, ∃ i ≥ n, ∀ j, ¬ (T j : Set ℕ) ⊆ insert i A) ∧
    ((∀ j, 2 ≤ (T j).card) → ∃ n : ℕ, ∀ i ≥ n, ∀ j, ¬ (T j : Set ℕ) ⊆ insert i A) := by
  have used (i j : ℕ) (sub : (T j : Set ℕ) ⊆ insert i A) : i ∈ T j := by
    by_contra ne
    exact safe j fun a ha => (Set.mem_insert_iff.mp (sub ha)).resolve_left
      (fun eq => ne (eq ▸ ha))
  constructor
  · intro n
    refine ⟨b n, inc.id_le n, fun j sub => ?_⟩
    obtain ⟨lo, hi⟩ := gap j _ (used _ j sub)
    rcases le_or_gt n j with le | gt
    · exact lo.not_ge (inc.monotone le)
    · exact hi.not_ge (inc.monotone gt)
  · intro big
    obtain ⟨M, bound⟩ := hf.exists_le
    refine ⟨b M, fun i hi j sub => ?_⟩
    have late : M ≤ j := by
      apply le_of_not_gt
      intro h
      exact (gap j _ (used _ j sub)).2.not_ge ((inc.monotone h).trans hi)
    have unique (x : ℕ) (hx : x ∈ T j) : x = i := by
      rcases sub hx with eq | ha
      · exact eq
      · have le : M ≤ b j := (inc.id_le M).trans (inc.monotone late)
        exact ((gap j x hx).1.not_ge ((bound x ha).trans le)).elim
    have small := Finset.card_le_one.mpr fun x hx y hy => (unique x hx).trans (unique y hy).symm
    exact Nat.not_succ_le_self 1 ((big j).trans small)

/-- One allowed family G protects all post-plateau budgets. A single
finite observation window suffices for every earlier budget. -/
theorem exists_match_shield (hp : TracePresentation Set.univ L)
    (hv : BudgetMatches (failureEdges L) v) (hle : v ≤ w) (hw : Monotone w)
    (hb : ∃ M, ∀ i, w i ≤ M) (strong : Prop) (hs : strong → ∃ r, 2 ≤ w r) :
    ∃ G : Set (Set ℕ), L ⊆ G ∧ (∀ s ∈ G, ∀ t : Set ℕ, t ⊆ s → t ∈ G) ∧
      (∀ A ∈ G, A.Finite → (∀ n : ℕ, ∃ i ≥ n, insert i A ∈ G) ∧
        (strong → ∃ n : ℕ, ∀ i ≥ n, insert i A ∈ G)) ∧
      ∃ g : ℕ → ℕ, ∀ K : Set (Set ℕ), K ⊆ G → WindowAgreement L K g →
        ∀ r, ∀ D : Finset ℕ, D.card ≤ r → ∃ t : Finset ℕ, t.card ≤ w r ∧
          (t : Set ℕ) ∉ K ∧ Disjoint t D := by
  obtain ⟨M, hM⟩ := hb
  have bdd : BddAbove (Set.range w) := ⟨M, by rintro _ ⟨i, rfl⟩; exact hM i⟩
  obtain ⟨m, hm⟩ := Nat.sSup_mem (Set.range_nonempty w) bdd
  have top (i : ℕ) : w i ≤ w m := hm.symm ▸ le_csSup bdd (Set.mem_range_self i)
  have plateau (j : ℕ) (hj : m ≤ j) : w j = w m := le_antisymm (top j) (hw hj)
  obtain ⟨b, T, inc, blocks⟩ := separated_nonfaces hp hv hle plateau
  let G := {A : Set ℕ | ∀ j, ¬ (T j : Set ℕ) ⊆ A}
  have down := ((tracePresentation_iff _ _).mp hp).2.2.1
  refine ⟨G, fun A ha j sub => (blocks j).2.1 (down _ ha _ sub),
    fun _ h _ sub j bad => h j (bad.trans sub), ?_, ?_⟩
  · intro A ha hf
    obtain ⟨weak, all⟩ := safe_insertions inc (fun j => (blocks j).2.2) ha hf
    refine ⟨weak, fun h => all (fun j => ?_)⟩
    obtain ⟨r, hr⟩ := hs h
    rw [(blocks j).1]
    exact hr.trans (top r)
  · choose d hd using exists_window_witness hp hv hle
    refine ⟨fun _ => (Finset.range m).sup d, fun K sub agree r D hD => ?_⟩
    rcases lt_or_ge r m with early | late
    · obtain ⟨t, size, inside, bad, dis⟩ := hd r D hD
      have le : d r ≤ (Finset.range m).sup d := Finset.le_sup (Finset.mem_range.mpr early)
      exact ⟨t, size.le, fun ht => bad ((agree t (fun i hi => (inside i hi).trans_le le)).mp ht),
        dis⟩
    · obtain ⟨j, upper⟩ := D.finite_toSet.exists_le
      refine ⟨T j, ((blocks j).1.trans (plateau r late).symm).le,
        fun ht => sub ht j Set.Subset.rfl, Finset.disjoint_left.mpr ?_⟩
      intro i hi hmem
      exact (blocks j).2.2 i hi |>.1.not_ge ((upper i hmem).trans (inc.id_le j))

end InfiniteFamilies
