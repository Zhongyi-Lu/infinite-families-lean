import InfiniteFamilies.ExactOmissions

/-!
Two independent obstructions to ordered deletion laws. A missing pair
destroys closure of finite transversals under intersection. A second
example has that closure but leaves one label permanently unforced.
-/

namespace InfiniteFamilies

/-- All sets of size at most two except for the pair {0, 1}. -/
def missingPair : Set (Set ℕ) :=
  {s | s ∈ capacityFamily (fun _ => 2) ∧ ¬ (0 ∈ s ∧ 1 ∈ s)}

theorem missingPair_finset (t : Finset ℕ) :
    (t : Set ℕ) ∈ missingPair ↔ t.card ≤ 2 ∧ ¬ (0 ∈ t ∧ 1 ∈ t) := by
  simp only [missingPair, Set.mem_ofPred_eq, capacityFamily_finset, Finset.mem_coe]
  refine and_congr ⟨fun h => ?_, fun h _ _ => h⟩ Iff.rfl
  by_cases hn : t.Nonempty
  · obtain ⟨i, hi⟩ := hn
    exact h i hi
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

theorem missingPair_presentation : TracePresentation Set.univ missingPair := by
  obtain ⟨he, hf, hd, hc⟩ := capacityFamily_properties (fun _ => 2)
  apply (tracePresentation_iff _ _).mpr
  refine ⟨⟨he, by simp⟩, fun s h => hf s h.1, ?_, ?_, fun _ _ => Set.mem_univ _⟩
  · exact fun s h t ht => ⟨hd s h.1 t ht, fun h' => h.2 ⟨ht h'.1, ht h'.2⟩⟩
  · have op (i : ℕ) : IsOpen {b : Branch | b i = true} :=
      ((isClopen_discrete {true}).preimage (continuous_apply i)).isOpen
    exact hc.inter ((op 0).inter (op 1)).isClosed_compl

/-- Either a fresh triple survives, or the missing pair itself survives. -/
theorem missingPair_survival (D : Finset ℕ) (k : ℕ) :
    ¬ Hits (failureEdges missingPair k) D ↔
      3 ≤ k ∨ (2 ≤ k ∧ 0 ∉ D ∧ 1 ∉ D) := by
  rw [failureEdges, not_hits_minimalEdges_iff]
  constructor
  · rintro ⟨t, ht, hd, bad⟩
    by_cases big : 3 ≤ k
    · exact Or.inl big
    have pair : 0 ∈ t ∧ 1 ∈ t :=
      not_not.mp fun h => bad ((missingPair_finset t).mpr ⟨by omega, h⟩)
    have lower : 2 ≤ t.card := by
      by_contra! h
      exact zero_ne_one (Finset.card_le_one.mp (by omega : t.card ≤ 1) _ pair.1 _ pair.2)
    exact Or.inr ⟨lower.trans ht, Finset.disjoint_left.mp hd pair.1,
      Finset.disjoint_left.mp hd pair.2⟩
  · rintro (hk | ⟨hk, h0, h1⟩)
    · obtain ⟨t, ht, eq⟩ := (Set.infinite_univ.sdiff D.finite_toSet).exists_subset_card_eq 3
      refine ⟨t, eq.le.trans hk, Finset.disjoint_left.mpr fun _ hi => (ht hi).2, ?_⟩
      rw [missingPair_finset, eq]
      simp
    · exact ⟨{0, 1}, by simpa using hk, by simp [h0, h1], by rw [missingPair_finset]; simp⟩

def twoThenThree (r : ℕ) : ℕ := if r = 0 then 2 else 3

theorem missingPair_budget : BudgetMatches (failureEdges missingPair) twoThenThree := by
  intro r k
  simp only [missingPair_survival, twoThenThree]
  constructor
  · intro h
    split
    · rcases h ∅ (by simp) with h | h
      · omega
      · exact h.1
    · simpa using h {0} (by simp; omega)
  · intro h D hd
    split at h
    · have eq : D = ∅ := Finset.card_eq_zero.mp (by omega)
      exact Or.inr ⟨h, by simp [eq]⟩
    · exact Or.inl h

theorem missingPair_hits :
    Hits (failureEdges missingPair 2) {0} ∧
    Hits (failureEdges missingPair 2) {1} ∧
    ¬ Hits (failureEdges missingPair 2) ∅ := by
  refine ⟨not_not.mp ?_, not_not.mp ?_, ?_⟩ <;> simp [missingPair_survival]

/-- Every label is eventually forced, but the two singleton transversals
have an empty intersection which is not a transversal. -/
theorem missingPair_obstruction :
    unforcedVertices (failureEdges missingPair) = ∅ ∧
    ¬ HitMeetClosed (failureEdges missingPair) := by
  constructor
  · apply Set.eq_empty_of_forall_notMem
    intro i hi
    exact hi 3 fun D hD => ((missingPair_survival D 3).mpr (Or.inl le_rfl) hD).elim
  · intro hm
    obtain ⟨h0, h1, bad⟩ := missingPair_hits
    exact bad (by simpa using hm 2 _ _ h0 h1)

theorem missingPair_no_joint (S : Set ℕ) (w : ℕ → ℕ) (σ : ℕ ↪ ℕ) :
    ¬ JointWidth S missingPair w σ := fun h =>
  missingPair_obstruction.2 ((jointWidth_iff _ _ _ _).mp h).2.2.2.meet

/-- For comparison, forbidding every pair through 0 instead gives the
same budget, now realized by the identity ordering of all labels. -/
theorem twoThenThree_full_order :
    let K := capacityFamily (fun i => if i = 0 then 1 else 2)
    BudgetMatches (failureEdges K) twoThenThree ∧
      JointWidth Set.univ K twoThenThree (Equiv.refl ℕ).toEmbedding := by
  intro K
  have law : OrderedHits (failureEdges K) twoThenThree (Equiv.refl ℕ).toEmbedding := by
    intro D k
    rw [failureEdges, hits_capacity_edges_iff]
    apply forall_congr'
    intro i
    refine imp_congr ?_ Iff.rfl
    by_cases hi : i = 0 <;> simp [twoThenThree, hi] <;> omega
  have hb := law.budget (by intro i j h; unfold twoThenThree; split_ifs <;> omega)
  refine ⟨hb, (jointWidth_iff _ _ _ _).mpr ⟨Set.infinite_univ, ?_, hb, law⟩⟩
  obtain ⟨he, hf, hd, hc⟩ := capacityFamily_properties (fun i => if i = 0 then 1 else 2)
  exact (tracePresentation_iff _ _).mpr ⟨he, hf, hd, hc, fun _ _ => Set.mem_univ _⟩

/-- Conversely, an unbounded profile can have meet-closed transversal
families while one label remains unforced. Partial enumeration works,
and no permutation of the same center coordinates works. -/
theorem exists_single_unforced_obstruction :
    ∃ K, TracePresentation (Set.Ioi 0) K ∧
      BudgetMatches (failureEdges K) (fun i => i + 1) ∧
      HitMeetClosed (failureEdges K) ∧ (∃ i, unforcedVertices (failureEdges K) = {i}) ∧
      (∃ σ, JointWidth (Set.Ioi 0) K (fun i => i + 1) σ) ∧
      ¬ ∃ σ : Equiv.Perm ℕ, JointWidth (Set.Ioi 0) K (fun i => i + 1) σ.toEmbedding := by
  have hi : (Set.Ioi (0 : ℕ)).Infinite :=
    Set.infinite_of_injective_forall_mem (f := Nat.succ) Nat.succ_injective Nat.succ_pos
  have hw : Monotone (fun i : ℕ => i + 1) := fun _ _ h => Nat.succ_le_succ h
  obtain ⟨K, σ, h, eq⟩ := exists_joint_of_omission_mem hi hw Nat.succ_pos (q := 1) (by decide)
  obtain ⟨_, hp, hb, law⟩ := (jointWidth_iff _ _ _ _).mp h
  have hu : ¬ ∃ M, ∀ i : ℕ, i + 1 ≤ M :=
    fun ⟨M, hM⟩ => Nat.not_succ_le_self M (hM M)
  rw [law.range_compl hw hu] at eq
  obtain ⟨i, hsing⟩ := Set.encard_eq_one.mp (by simpa using eq)
  refine ⟨K, hp, hb, law.meet, ⟨i, hsing⟩, ⟨σ, h⟩, fun ex => ?_⟩
  exact (Set.singleton_nonempty i).ne_empty
    (hsing.symm.trans ((joint_permutation_iff _ _ _).mp ex).2.2.2.2)

end InfiniteFamilies
