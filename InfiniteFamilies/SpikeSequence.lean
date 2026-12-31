import InfiniteFamilies.LargeLimits

/-!
Incomparable finite extensions in a prescribed ambient family.
Each extension repeats a chosen finite support on a long prefix and
introduces no new test of size m below the prescribed threshold g m.
-/

namespace InfiniteFamilies

variable {S : Set ℕ} {H G : Set (Set ℕ)} {X : Set Branch}

/-- A growing chain of finite sets must eventually leave a compact
family of finite supports, since its union is a limit of the chain. -/
private theorem growing_chain_leaves (hp : TracePresentation S H)
    (B : ℕ → Finset ℕ) (mono : Monotone B) (big : ∀ n, n ≤ (B n).card) :
    ∃ n, (B n : Set ℕ) ∉ H := by
  obtain ⟨_, fin, _, closed, _⟩ := (tracePresentation_iff _ _).mp hp
  by_contra! all
  let U := ⋃ n, (B n : Set ℕ)
  have stage (i : ℕ) : ∃ n, i ∈ U → i ∈ B n := by
    by_cases h : i ∈ U
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun hi => (h hi).elim⟩
  choose f hf using stage
  have lim : U.boolIndicator ∈ closure (supportSpace H) := by
    apply closure_iff_finite_agreement.mpr
    intro D hD
    let n := hD.toFinset.sup f
    refine ⟨(B n : Set ℕ).boolIndicator, ?_, fun i hi => Bool.eq_iff_iff.mpr ?_⟩
    · change (B n : Set ℕ).boolIndicator ⁻¹' {true} ∈ H
      rw [Set.preimage_boolIndicator_true]
      exact all n
    · rw [← Set.mem_iff_boolIndicator, ← Set.mem_iff_boolIndicator]
      exact ⟨fun h => Set.mem_iUnion.mpr ⟨n, h⟩,
        fun h => mono (Finset.le_sup (hD.mem_toFinset.mpr hi)) (hf i h)⟩
  have mem : U.boolIndicator ⁻¹' {true} ∈ H := (closure_minimal Set.Subset.rfl closed) lim
  rw [Set.preimage_boolIndicator_true] at mem
  let n := U.ncard + 1
  have sub : (B n : Set ℕ) ⊆ U := Set.subset_iUnion (fun j => (B j : Set ℕ)) n
  have le := Set.ncard_le_ncard sub (fin U mem)
  rw [Set.ncard_coe_finset] at le
  exact (Nat.not_succ_le_self _) ((big n).trans le)

private def AdmissibleSpike (H G : Set (Set ℕ)) (A : Set ℕ) (g : ℕ → ℕ)
    (n : ℕ) (u : Finset ℕ) : Prop :=
  (u : Set ℕ) ∈ G ∧ A ⊆ (u : Set ℕ) ∧
    (∀ i ∈ u, i < n → i ∈ A) ∧
    ∀ t : Finset ℕ, t ⊆ u → (∀ i ∈ t, i < g t.card) → (t : Set ℕ) ∈ H

/-- A fresh point can be chosen far enough to be invisible to all
bounded tests that might use it, without any monotonicity of g. -/
private theorem spike_step {A : Set ℕ} {g : ℕ → ℕ} {n : ℕ}
    (grow : ∀ s ∈ G, s.Finite → ∀ r : ℕ, ∃ i ≥ r, insert i s ∈ G)
    (u : {u : Finset ℕ // AdmissibleSpike H G A g n u}) :
    ∃ v : {v : Finset ℕ // AdmissibleSpike H G A g n v},
      u.val ⊆ v.val ∧ v.val.card = u.val.card + 1 := by
  obtain ⟨mem, sub, early, test⟩ := u.property
  let m := (Finset.range (u.val.card + 2)).sup g
  obtain ⟨i, hi, face⟩ := grow _ mem u.val.finite_toSet (max (u.val.sup id + 1) (max n m))
  obtain ⟨far, late⟩ := max_le_iff.mp hi
  have fresh : i ∉ u.val := fun h =>
    (Nat.not_succ_le_self _) (far.trans (Finset.le_sup (f := id) h))
  refine ⟨⟨insert i u.val, ?_⟩, Finset.subset_insert _ _, Finset.card_insert_of_notMem fresh⟩
  refine ⟨by rwa [Finset.coe_insert], sub.trans (Finset.subset_insert i u.val), ?_, ?_⟩
  · intro j hj small
    rcases Finset.mem_insert.mp hj with rfl | h
    · exact (small.not_ge ((le_max_left _ _).trans late)).elim
    · exact early _ h small
  · intro t ht small
    have bound := Finset.card_le_card ht
    rw [Finset.card_insert_of_notMem fresh] at bound
    have low : g t.card ≤ m := Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le bound))
    have absent : i ∉ t := fun h => (small i h).not_ge (low.trans ((le_max_right _ _).trans late))
    exact test t (fun j hj => (Finset.mem_insert.mp (ht hj)).resolve_left
      (fun he => absent (he ▸ hj))) small

/-- Extend one old support to an arbitrarily large allowed size outside
the old family, preserving its prefix and every protected test. -/
theorem exists_spike_face (hS : S.Infinite) (hp : TracePresentation S H)
    {A : Set ℕ} (ha : A ∈ H) (g : ℕ → ℕ) (sub : H ⊆ G)
    (grow : ∀ s ∈ G, s.Finite → ∀ r : ℕ, ∃ i ≥ r, insert i s ∈ G) (n : ℕ) :
    ∃ b : Finset ℕ, (b : Set ℕ) ∉ H ∧ (b : Set ℕ) ∈ G ∧ b.card ∈ S ∧ n ≤ b.card ∧
      A ⊆ (b : Set ℕ) ∧ (∀ i ∈ b, i < n → i ∈ A) ∧
      ∀ t : Finset ℕ, t ⊆ b → (∀ i ∈ t, i < g t.card) → (t : Set ℕ) ∈ H := by
  obtain ⟨_, fin, down, _, _⟩ := (tracePresentation_iff _ _).mp hp
  obtain ⟨a, rfl⟩ := (fin _ ha).exists_finset_coe
  let U := {t : Finset ℕ // AdmissibleSpike H G (a : Set ℕ) g n t}
  let start : U := ⟨a, sub ha, Set.Subset.rfl, fun _ hi _ => hi, fun _ ht _ => down _ ha _ ht⟩
  choose f inc add using fun t : U => spike_step grow t
  let B := fun j : ℕ => (f^[j] start).val
  have mono : Monotone B := by
    apply monotone_nat_of_le_succ
    intro j
    unfold B
    rw [Function.iterate_succ_apply']
    exact inc _
  have size (j : ℕ) : (B j).card = a.card + j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      unfold B at ih ⊢
      rw [Function.iterate_succ_apply', add, ih]
      omega
  obtain ⟨j, bad⟩ := growing_chain_leaves hp B mono
    (fun i => by rw [size]; exact Nat.le_add_left _ _)
  obtain ⟨q, hq, large⟩ := hS.exists_gt (max n (a.card + j))
  let r := q - a.card
  have jr : j ≤ r := by unfold r; omega
  have sr : (B r).card = q := by rw [size]; unfold r; omega
  obtain ⟨mem, contains, early, tests⟩ := (f^[r] start).property
  exact ⟨B r, fun h => bad (down _ h _ (mono jr)), mem, sr.symm ▸ hq,
    by rw [sr]; omega, contains, early, tests⟩

/-- Repeat every point infinitely often using a pairing function. -/
private theorem repeat_patterns (hne : X.Nonempty)
    (fin : ∀ x ∈ X, ({i | x i = true} : Set ℕ).Finite) :
    ∃ a : ℕ → Branch, (∀ n, a n ∈ X) ∧ ∀ x ∈ X, ∀ r, ∃ n ≥ r, a n = x := by
  have count : X.Countable := by
    refine (Set.countable_range (fun t : Finset ℕ => (t : Set ℕ).boolIndicator)).mono ?_
    intro x hx
    obtain ⟨t, ht⟩ := (fin x hx).exists_finset_coe
    refine ⟨t, funext fun i => Bool.eq_iff_iff.mpr ?_⟩
    rw [← Set.mem_iff_boolIndicator, ht]
    rfl
  obtain ⟨f, hf⟩ := count.exists_eq_range hne
  refine ⟨fun n => f n.unpair.1, fun n => hf ▸ Set.mem_range_self _, ?_⟩
  rw [hf]
  rintro _ ⟨k, rfl⟩ r
  exact ⟨Nat.pair k r, Nat.right_le_pair _ _, by simp⟩

/-- Choose incomparable extensions with growing sizes. At each step the
protected prefix contains every previous extension. Containment of an
older extension would put it in the hereditary family it already left. -/
theorem exists_spike_sequence (hS : S.Infinite) (hp : TracePresentation S H)
    (hne : X.Nonempty) (hx : ∀ a ∈ X, {i | a i = true} ∈ H) (g : ℕ → ℕ)
    (sub : H ⊆ G) (grow : ∀ A ∈ G, A.Finite → ∀ n : ℕ, ∃ i ≥ n, insert i A ∈ G) :
    ∃ (a : ℕ → Branch) (B : ℕ → Finset ℕ), (∀ n, a n ∈ X) ∧
      (∀ x ∈ X, ∀ r, ∃ n ≥ r, a n = x) ∧
      (∀ n, (B n : Set ℕ) ∉ H ∧ (B n : Set ℕ) ∈ G ∧ (B n).card ∈ S ∧ n ≤ (B n).card) ∧
      (∀ m n, m ≠ n → ¬ B m ⊆ B n) ∧
      (∀ n, ∀ i < n, (B n : Set ℕ).boolIndicator i = a n i) ∧
      ∀ n, ∀ t : Finset ℕ, t ⊆ B n → (∀ i ∈ t, i < g t.card) → (t : Set ℕ) ∈ H := by
  obtain ⟨_, fin, down, _, _⟩ := (tracePresentation_iff _ _).mp hp
  obtain ⟨a, ha, repeats⟩ := repeat_patterns hne (fun x h => fin _ (hx x h))
  choose P bad allow size big inc early tests using
    fun n r : ℕ => exists_spike_face hS hp (hx _ (ha n)) g sub grow r
  let cut : ℕ → ℕ := Nat.rec 0 fun n r =>
    max r (max (P n r).card ((P n r).sup id)) + 1
  let B n := P n (cut n)
  have step (n : ℕ) : cut (n+1) =
      max (cut n) (max (B n).card ((B n).sup id)) + 1 := rfl
  have strict : StrictMono cut := strictMono_nat_of_lt_succ fun n => by
    rw [step]
    omega
  have earlier (m n : ℕ) (lt : m < n) :
      (B m).card < cut n ∧ (B m).sup id < cut n := by
    have le : cut (m+1) ≤ cut n := strict.monotone lt
    rw [step] at le
    omega
  refine ⟨a, B, ha, repeats, fun n =>
    ⟨bad n _, allow n _, size n _, (strict.id_le n).trans (big n _)⟩,
    ?_, ?_, fun n => tests n _⟩
  · intro m n ne subset
    rcases lt_or_gt_of_ne ne with lt | gt
    · apply bad m (cut m)
      apply down _ (hx _ (ha n))
      intro i hi
      have bound : i ≤ (B m).sup id := Finset.le_sup (f := id) hi
      exact early n _ i (subset hi) (bound.trans_lt (earlier m n lt).2)
    · exact (earlier n m gt).1.not_ge ((big m _).trans (Finset.card_le_card subset))
  · intro n i hi
    apply Bool.eq_iff_iff.mpr
    rw [← Set.mem_iff_boolIndicator]
    exact ⟨fun h => early n _ i h (hi.trans_le (strict.id_le n)), fun h => inc n _ h⟩

end InfiniteFamilies
