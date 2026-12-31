import InfiniteFamilies.JointProfile
import InfiniteFamilies.UnforcedLimit

/-!
An unbounded profile has a rigid set of omissions. For a fixed spectrum
and an unspecified failure family, the possible exact omission counts of
such profiles are *all* members of the spectrum, not just its minimum.
-/

namespace InfiniteFamilies

open scoped ENat

variable {S : Set ℕ} {K : Set (Set ℕ)} {w : ℕ → ℕ} {σ : ℕ ↪ ℕ}

/-- When the local profile is unbounded, every level admits a finite hit. -/
theorem BudgetMatches.finite_hits {H : ℕ → Set (Finset ℕ)} (h : BudgetMatches H w)
    (hu : ¬ ∃ M, ∀ i, w i ≤ M) (k : ℕ) : ∃ D, Hits (H k) D := by
  by_contra hn
  exact hu ⟨k, fun r => (h r k).mp fun D _ hit => hn ⟨D, hit⟩⟩

/-- In every ordered unbounded realization the omitted positions form a
fixed finite face, and their cardinality is compulsory in every spectrum
realizing K. No optimality assumption on the number of omissions is needed. -/
theorem JointWidth.omissions (h : JointWidth S K w σ) (hu : ¬ ∃ M, ∀ i, w i ≤ M) :
    (Set.range σ)ᶜ = unforcedVertices (failureEdges K) ∧
    (Set.range σ)ᶜ.Finite ∧ (Set.range σ)ᶜ.ncard ∈ forcedSizes K ∧
    (Set.range σ)ᶜ.ncard ∈ S := by
  obtain ⟨_, hp, hb, law⟩ := (jointWidth_iff _ _ _ _).mp h
  have eq := law.range_compl (hb.monotone_pos hp.univ).1 hu
  have mem := unforcedVertices_ncard_mem_forcedSizes hp.univ law.meet (hb.finite_hits hu)
  rw [eq]
  exact ⟨rfl, unforcedVertices_finite hp.univ law.meet, mem,
    ((tracePresentation_iff_forcedSizes S K).mp hp).2.2.2.2 mem⟩

theorem JointWidth.omitted_root (h : JointWidth S K w σ) (hu : ¬ ∃ M, ∀ i, w i ≤ M) :
    ∃ f : ℕ → Branch, (∀ n, f n ∈ maximalPatterns K) ∧
      StrictMono (fun n => ({i | f n i = true} : Set ℕ).ncard) ∧
      ∀ i j, i ≠ j → {a | f i a = true} ∩ {a | f j a = true} = (Set.range σ)ᶜ := by
  obtain ⟨_, hp, hb, law⟩ := (jointWidth_iff _ _ _ _).mp h
  rw [(h.omissions hu).1]
  exact unforcedVertices_delta hp.univ law.meet (hb.finite_hits hu)

/-- Any permitted value can serve as a common trace prefix. The omitted
count is computed in the natural coordinates of the full center. -/
theorem exists_joint_of_omission_mem (hS : S.Infinite) (hw : Monotone w)
    (hp : ∀ i, 0 < w i) {q : ℕ} (hq : q ∈ S) :
    ∃ K σ, JointWidth S K w σ ∧ (Set.range σ)ᶜ.encard = (q : ℕ∞) := by
  let R := S \ Set.Iio q
  have hi : R.Infinite := hS.sdiff (Set.finite_Iio q)
  have least : IsLeast R q := ⟨⟨hq, Nat.lt_irrefl q⟩, fun _ h => le_of_not_gt h.2⟩
  let g := fun i => w i - 1
  have hg : Monotone g := fun _ _ h => Nat.sub_le_sub_right (hw h) 1
  obtain ⟨m, T, hm, ht, hf, size, threshold, _⟩ := exists_reduced_traces hi hg
  obtain rfl := hm.unique least
  obtain ⟨P, a, hc, fin, card, skip, cost⟩ := exists_shift_trace ht hf threshold m
  let K := {s : Set ℕ | ∃ b, s ⊆ P b}
  have pres : TracePresentation S K := by
    refine ⟨P, hc, fin, fun b => ?_, fun _ => Iff.rfl⟩
    rw [card]
    exact (size b).1
  have law : OrderedHits (failureEdges K) w a := by
    intro D k
    apply not_iff_not.mp
    rw [failureEdges, not_hits_minimalEdges_iff]
    have eq := cost (Function.Embedding.refl ℕ) D k
    have shift (i : ℕ) : g i < k ↔ w i ≤ k := by
      unfold g
      have := hp i
      omega
    simp only [Function.Embedding.refl_apply, Function.Embedding.trans_apply, shift] at eq
    simp only [Finset.disjoint_left, K, Set.mem_ofPred_eq, not_exists]
    push Not
    exact eq.trans (exists_congr fun _ => and_comm)
  refine ⟨K, a, (jointWidth_iff _ _ _ _).mpr ⟨hS, pres, law.budget hw, law⟩, ?_⟩
  have diff := skip (Function.Embedding.refl ℕ)
  have eq : Set.range (Function.Embedding.refl ℕ) \
      Set.range (a.trans (Function.Embedding.refl ℕ)) = (Set.range a)ᶜ := by
    change Set.range (@id ℕ) \ Set.range a = _
    rw [Set.range_id, Set.compl_eq_univ_sdiff]
  rw [eq] at diff
  rw [← diff.1.cast_ncard_eq, diff.2]

/-- Reserve arbitrarily many late positions while leaving an infinite list. -/
private theorem exists_missing_tail (L : ℕ) (q : ℕ∞) :
    ∃ B : Set ℕ, B.encard = q ∧ Bᶜ.Infinite ∧ ∀ i ∈ B, L ≤ i := by
  let a (i : ℕ) := L + 2*i
  have ha : Function.Injective a := by intro i j; unfold a; omega
  have hi := Set.infinite_range_of_injective ha
  have htail (i : ℕ) (h : i ∈ Set.range a) : L ≤ i := by
    obtain ⟨j, rfl⟩ := h
    exact Nat.le_add_right _ _
  induction q using ENat.recTopCoe with
  | top =>
    refine ⟨Set.range a, Set.encard_eq_top hi, ?_, htail⟩
    apply Set.infinite_of_injective_forall_mem (f := fun i : ℕ => L + 2*i + 1)
    · intro i j h
      change L + 2*i + 1 = L + 2*j + 1 at h
      omega
    · rintro i ⟨j, he⟩
      unfold a at he
      omega
  | coe n =>
    obtain ⟨t, ht, card⟩ := hi.exists_subset_card_eq n
    refine ⟨↑t, by rw [Set.encard_coe_eq_coe_finsetCard, card], ?_, fun i h => htail i (ht h)⟩
    rw [Set.compl_eq_univ_sdiff]
    exact Set.infinite_univ.sdiff t.finite_toSet

theorem exists_joint_bounded_omissions (hS : S.Infinite) (hw : Monotone w)
    (hp : ∀ i, 0 < w i) (hb : ∃ M, ∀ i, w i ≤ M) (q : ℕ∞) :
    ∃ K σ, JointWidth S K w σ ∧ (Set.range σ)ᶜ.encard = q := by
  obtain ⟨F, z, e, hf, hc, hs, hz, he, hit, per, rob⟩ :=
    (spectrum_width_profile_iff S w).mp ⟨hS, hw, hp, Or.inr hb⟩
  let K := FailedTests F {x | x 0 = false} e
  have base : JointWidth S K w (Function.Embedding.refl _) :=
    ⟨F, z, e, ⟨hf, hc, hs, hz, he⟩, rfl, hit, per, rob⟩
  obtain ⟨_, pres, budget, law⟩ := (jointWidth_iff _ _ _ _).mp base
  obtain ⟨M, hM⟩ := hb
  have bdd : BddAbove (Set.range w) := ⟨M, by rintro _ ⟨i, rfl⟩; exact hM i⟩
  obtain ⟨L, hL⟩ := Nat.sSup_mem (Set.range_nonempty w) bdd
  have top (i : ℕ) : w i ≤ w L := hL.symm ▸ le_csSup bdd (Set.mem_range_self i)
  obtain ⟨B, size, inf, late⟩ := exists_missing_tail L q
  have full (i : ℕ) : i ∈ ⋃ k, forcedVertices (failureEdges K k) :=
    Set.mem_iUnion.mpr ⟨w i, law.forced i⟩
  have keep (k : ℕ) (fin : (forcedVertices (failureEdges K k)).Finite) :
      forcedVertices (failureEdges K k) ⊆ Bᶜ := by
    intro i hi hB
    have hki : w i ≤ k :=
      ((orderedHits_perm_iff (H := failureEdges K) hw (Equiv.refl ℕ)).mp law).2 k i |>.mp hi
    have all : ∀ j, w j ≤ k := fun j => ((top j).trans (hw (late i hB))).trans hki
    apply Set.infinite_univ (fin.subset ?_)
    exact fun j _ D hd => (law D k).mp hd j (all j)
  obtain ⟨σ, good, eq⟩ := (joint_retained_iff S K w Bᶜ).mpr
    ⟨hS, pres, budget, law.meet, inf, fun i _ => full i, keep⟩
  exact ⟨K, σ, good, by rw [eq, compl_compl, size]⟩

/-- Complete classification with an *exact* number of omitted labels.
Here ⊤ represents countably many omissions. -/
theorem exact_omissions_iff (S : Set ℕ) (w : ℕ → ℕ) (q : ℕ∞) :
    (∃ K σ, JointWidth S K w σ ∧ (Set.range σ)ᶜ.encard = q) ↔
      S.Infinite ∧ Monotone w ∧ (∀ i, 0 < w i) ∧
        ((∃ M, ∀ i, w i ≤ M) ∨ ∃ n ∈ S, (n : ℕ∞) = q) := by
  constructor
  · rintro ⟨K, σ, h, rfl⟩
    obtain ⟨hi, pres, budget, _⟩ := (jointWidth_iff _ _ _ _).mp h
    obtain ⟨hw, hp⟩ := budget.monotone_pos pres.univ
    refine ⟨hi, hw, hp, or_iff_not_imp_left.mpr fun hu => ?_⟩
    obtain ⟨_, fin, _, mem⟩ := h.omissions hu
    exact ⟨_, mem, fin.cast_ncard_eq⟩
  · rintro ⟨hi, hw, hp, hb | ⟨n, hn, rfl⟩⟩
    · exact exists_joint_bounded_omissions hi hw hp hb _
    · exact exists_joint_of_omission_mem hi hw hp hn

end InfiniteFamilies
