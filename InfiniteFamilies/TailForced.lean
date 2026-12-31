import InfiniteFamilies.TailLink
import InfiniteFamilies.WidthLimits

/-!
Maximal faces of the tail-extension family are limits of arbitrarily large
maximal faces of K. To exclude a finite window of unwanted vertices, combine
a bounded obstruction per vertex on one common tail. No intersection
stability of finite transversals is needed.
-/

namespace InfiniteFamilies

variable {K : Set (Set ℕ)} {a : Branch}

/-- A vertex outside a maximal tail face can be ruled out by a bounded
witness arbitrarily far along the tail, relative to that face. -/
private theorem tail_exclusion
    (down : ∀ s ∈ K, ∀ t : Set ℕ, t ⊆ s → t ∈ K)
    (ha : a ∈ maximalPatterns (tailLinks K)) (i : ℕ) :
    ∃ k : ℕ, ∀ n : ℕ, ∃ t : Finset ℕ, t.card ≤ k ∧ (∀ j ∈ t, n ≤ j) ∧
      ∀ s ∈ K, {j | a j = true} ⊆ s → (t : Set ℕ) ⊆ s → i ∈ s → a i = true := by
  by_cases hi : a i = true
  · exact ⟨0, fun _ => ⟨∅, by simp, by simp, fun _ _ _ _ _ => hi⟩⟩
  let A := {j | a j = true}
  have bad : insert i A ∉ tailLinks K := fun h =>
    hi (ha.2 _ h (Set.subset_insert i A) (Set.mem_insert i A))
  change ¬ ∀ k : ℕ, ∃ n : ℕ, ∀ t : Finset ℕ, t.card ≤ k →
    (∀ j ∈ t, n ≤ j) → insert i A ∪ (t : Set ℕ) ∈ K at bad
  push Not at bad
  obtain ⟨k, hk⟩ := bad
  refine ⟨k, fun n => ?_⟩
  obtain ⟨t, ht, late, hbad⟩ := hk n
  exact ⟨t, ht, late, fun s hs sub inc his =>
    (hbad (down s hs _ (Set.union_subset (Set.insert_subset his sub) inc))).elim⟩

/-- Match any finite observation window while containing the entire tail
face and meeting an arbitrary lower bound on the size of the extension. -/
theorem maximal_tailLinks_large_extension (hp : TracePresentation Set.univ K)
    (ha : a ∈ maximalPatterns (tailLinks K)) (N : ℕ) (D : Finset ℕ) :
    ∃ b ∈ largeMaximalPatterns K N, {i | a i = true} ⊆ {i | b i = true} ∧
      ∀ i ∈ D, b i = a i := by
  obtain ⟨_, fin, down, closed, _⟩ := (tracePresentation_iff _ _).mp hp
  choose k hk using tail_exclusion down ha
  obtain ⟨n, hn⟩ := ha.1 (N + ∑ i ∈ D, k i)
  choose p size late exclude using fun i => hk i n
  let v := Finset.Ico n (n + N)
  have hv : v.card = N := by simp [v]
  let t := v ∪ D.biUnion p
  have bound : t.card ≤ N + ∑ i ∈ D, k i :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add hv.le
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => size i)))
  have tail : ∀ i ∈ t, n ≤ i := by
    intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · exact (Finset.mem_Ico.mp h).1
    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h
      exact late j i hj
  obtain ⟨b, hb, ext⟩ := exists_maximal_pattern closed (hn t bound tail)
  have sub : {i | a i = true} ⊆ {i | b i = true} := Set.subset_union_left.trans ext
  refine ⟨b, ⟨hb, ?_⟩, sub, fun i hi => Bool.eq_iff_iff.mpr ⟨?_, fun h => sub h⟩⟩
  · have vinc : (v : Set ℕ) ⊆ {i | b i = true} := fun _ hj =>
      ext (Or.inr (Finset.mem_union_left _ hj))
    rw [← hv, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard vinc (fin _ hb.1)
  · exact exclude i _ hb.1 sub (fun _ hj =>
      ext (Or.inr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hj⟩))))

theorem maximal_tailLinks_limit (hp : TracePresentation Set.univ K)
    (ha : a ∈ maximalPatterns (tailLinks K)) (N : ℕ) :
    a ∈ closure (largeMaximalPatterns K N) := by
  apply closure_iff_finite_agreement.mpr
  intro D hD
  obtain ⟨b, hb, _, agree⟩ := maximal_tailLinks_large_extension hp ha N hD.toFinset
  exact ⟨b, hb, fun i hi => agree i (hD.mem_toFinset.mpr hi)⟩

theorem closure_maximal_tailLinks_subset_large (hp : TracePresentation Set.univ K) (N : ℕ) :
    closure (maximalPatterns (tailLinks K)) ⊆ closure (largeMaximalPatterns K N) :=
  closure_minimal (fun _ ha => maximal_tailLinks_limit hp ha N) isClosed_closure

theorem closure_maximal_tailLinks_subset (hp : TracePresentation Set.univ K) :
    closure (maximalPatterns (tailLinks K)) ⊆ closure (maximalPatterns K) :=
  (closure_maximal_tailLinks_subset_large hp 0).trans (closure_mono fun _ hb => hb.1)

/-- Each size forced by the tail family is already forced by K. -/
theorem forcedSizes_tailLinks_subset (hp : TracePresentation Set.univ K) :
    forcedSizes (tailLinks K) ⊆ forcedSizes K := by
  rintro _ ⟨b, hb, fin, size⟩
  exact ⟨b, closure_maximal_tailLinks_subset hp hb, fin, size⟩

/-- A fixed root is approximated at every threshold iff a single delta
system of maximal faces has that root and strictly increasing sizes. -/
theorem large_maximal_closure_iff_strict_delta (hp : TracePresentation Set.univ K)
    (a : Branch) :
    (∀ N, a ∈ closure (largeMaximalPatterns K N)) ↔
      ∃ f : ℕ → Branch, (∀ n, f n ∈ maximalPatterns K) ∧
        StrictMono (fun n => ({i | f n i = true} : Set ℕ).ncard) ∧
        ∀ m n, m ≠ n → {i | f m i = true} ∩ {i | f n i = true} = {i | a i = true} := by
  constructor
  · intro h
    obtain ⟨_, fin, _, closed, _⟩ := (tracePresentation_iff _ _).mp hp
    let supp (b : Branch) := {i | b i = true}
    have sub : closure (largeMaximalPatterns K 0) ⊆ {b : Branch | supp b ∈ K} :=
      closure_minimal (fun _ hb => hb.1.1) closed
    have fa := fin _ (sub (h 0))
    let P (b : Branch) := b ∈ maximalPatterns K ∧ supp a ⊆ supp b
    let R (b c : Branch) := (supp b).ncard < (supp c).ncard ∧ supp b ∩ supp c = supp a
    have pick (s : Finset Branch) (hs : ∀ b ∈ s, P b) : ∃ c, P c ∧ ∀ b ∈ s, R b c := by
      let D := supp a ∪ ⋃ b ∈ (s : Set Branch), supp b
      have fd : D.Finite := fa.union (s.finite_toSet.biUnion fun b hb => fin _ (hs b hb).1.1)
      obtain ⟨c, ⟨hc, size⟩, agree⟩ :=
        closure_iff_finite_agreement.mp (h (D.ncard + 1)) D fd
      have inc : supp a ⊆ supp c := fun i hi => (agree i (Or.inl hi)).trans hi
      refine ⟨c, ⟨hc, inc⟩, fun b hb => ?_⟩
      have bd : supp b ⊆ D := fun _ hi => Or.inr (Set.mem_iUnion₂.mpr ⟨b, hb, hi⟩)
      exact ⟨lt_of_le_of_lt (Set.ncard_le_ncard bd fd) size,
        Set.Subset.antisymm (fun i hi => (agree i (bd hi.1)).symm.trans hi.2)
          (Set.subset_inter (hs b hb).2 inc)⟩
    obtain ⟨f, hf, pair⟩ := exists_seq_of_forall_finset_exists P R pick
    refine ⟨f, fun n => (hf n).1, fun i j hij => (pair i j hij).1, fun i j hij => ?_⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (pair i j hlt).2
    · exact (Set.inter_comm _ _).trans (pair j i hgt).2
  · rintro ⟨f, hf, inc, pair⟩ N
    apply mem_closure_of_tendsto (tendsto_delta_root pair)
    exact (Filter.eventually_ge_atTop N).mono fun n hn => ⟨hf n, hn.trans (inc.id_le n)⟩

/-- Even limit points of maximal tail faces are roots of delta systems of
maximal faces of K with strictly increasing sizes. -/
theorem closure_maximal_tailLinks_delta (hp : TracePresentation Set.univ K)
    (ha : a ∈ closure (maximalPatterns (tailLinks K))) :
    ∃ f : ℕ → Branch, (∀ n, f n ∈ maximalPatterns K) ∧
      StrictMono (fun n => ({i | f n i = true} : Set ℕ).ncard) ∧
      ∀ m n, m ≠ n → {i | f m i = true} ∩ {i | f n i = true} = {i | a i = true} :=
  (large_maximal_closure_iff_strict_delta hp a).mp
    (fun N => closure_maximal_tailLinks_subset_large hp N ha)

theorem maximal_tailLinks_delta (hp : TracePresentation Set.univ K)
    (ha : a ∈ maximalPatterns (tailLinks K)) :
    ∃ f : ℕ → Branch, (∀ n, f n ∈ maximalPatterns K) ∧
      StrictMono (fun n => ({i | f n i = true} : Set ℕ).ncard) ∧
      ∀ m n, m ≠ n → {i | f m i = true} ∩ {i | f n i = true} = {i | a i = true} :=
  closure_maximal_tailLinks_delta hp (subset_closure ha)

end InfiniteFamilies
