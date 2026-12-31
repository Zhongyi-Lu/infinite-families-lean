import InfiniteFamilies.Embedding
import InfiniteFamilies.Levels

/-! Finite disjunctions of positive membership tests on the branch space. -/

namespace InfiniteFamilies

open Topology

/-- Each alternative asks for at most `k` labels, none of them in the forbidden set `D`.
An empty conjunction accepts every branch, and an empty disjunction accepts none. -/
def PositiveCover (F : Branch → Set ℕ) (U : Set Branch) (D : Finset ℕ) (k : ℕ) : Prop :=
  ∃ C : Finset (Finset ℕ), (∀ t ∈ C, t.card ≤ k ∧ Disjoint t D) ∧
    ∀ x, x ∈ U ↔ ∃ t ∈ C, (↑t : Set ℕ) ⊆ F x

private theorem finite_cover_of_local_tests {ι : Type*} {F : Branch → Set ι}
    (hc : ∀ i, IsClopen {x | i ∈ F x}) {U : Set Branch} (hu : IsCompact U)
    (P : Finset ι → Prop)
    (h : ∀ x ∈ U, ∃ t : Finset ι, P t ∧ (t : Set ι) ⊆ F x ∧
      ∀ y, (t : Set ι) ⊆ F y → y ∈ U) :
    ∃ C : Finset (Finset ι), (∀ t ∈ C, P t) ∧ ∀ x, x ∈ U ↔ ∃ t ∈ C, (t : Set ι) ⊆ F x := by
  classical
  let B (t : Finset ι) : Set Branch := {x | (t : Set ι) ⊆ F x}
  let good : Set (Finset ι) := {t | P t ∧ B t ⊆ U}
  have op (t : Finset ι) (_ : t ∈ good) : IsOpen (B t) := by
    have eq : B t = ⋂ i ∈ t, {x | i ∈ F x} := by
      ext x
      simp [B, Set.subset_def]
    rw [eq]
    exact (isClopen_biInter_finset fun i _ => hc i).isOpen
  have cover : U ⊆ ⋃ t ∈ good, B t := by
    intro x hx
    obtain ⟨t, ht, hx', hU⟩ := h x hx
    exact Set.mem_iUnion₂.mpr ⟨t, ⟨ht, fun {y} hy => hU y hy⟩, hx'⟩
  obtain ⟨S, hS, hfin, hcover⟩ := hu.elim_finite_subcover_image op cover
  refine ⟨hfin.toFinset, fun t ht => (hS (hfin.mem_toFinset.mp ht)).1, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    obtain ⟨t, ht, hx'⟩ := Set.mem_iUnion₂.mp (hcover hx)
    exact ⟨t, hfin.mem_toFinset.mpr ht, hx'⟩
  · rintro ⟨t, ht, hx⟩
    exact (hS (hfin.mem_toFinset.mp ht)).2 hx

/-- A pointwise bound on positive tests suffices for a finite cover with the same bound. -/
theorem positiveCover_iff {F : Branch → Set ℕ} {U : Set Branch} {D : Finset ℕ} {k : ℕ}
    (hc : Continuous (code F)) (hu : IsClopen U) :
    PositiveCover F U D k ↔ ∀ x ∈ U, ∃ t : Finset ℕ, t.card ≤ k ∧ Disjoint t D ∧
      (↑t : Set ℕ) ⊆ F x ∧ ∀ y, (↑t : Set ℕ) ⊆ F y → y ∈ U := by
  constructor
  · rintro ⟨C, hadm, hC⟩ x hx
    obtain ⟨t, ht, hx'⟩ := (hC x).mp hx
    exact ⟨t, (hadm t ht).1, (hadm t ht).2, hx', fun y hy => (hC y).mpr ⟨t, ht, hy⟩⟩
  · intro h
    apply finite_cover_of_local_tests ((continuous_code_iff F).mp hc) hu.isClosed.isCompact
      (fun t => t.card ≤ k ∧ Disjoint t D)
    intro x hx
    obtain ⟨t, hk, ht, hx', hU⟩ := h x hx
    exact ⟨t, ⟨hk, ht⟩, hx', hU⟩

/- For a fixed point of U, cover the complement by failures of individual tests
at that point. Then cover U by the resulting finite conjunctions. -/
private theorem finite_tests_of_separation {ι : Type*} {F : Branch → Set ι}
    (hc : ∀ i, IsClopen {x | i ∈ F x}) {U : Set Branch} (hu : IsClopen U) {D : Finset ι}
    (h : ∀ x ∈ U, ∀ y ∉ U, ¬ F x \ (D : Set ι) ⊆ F y) :
    ∃ C : Finset (Finset ι), (∀ t ∈ C, Disjoint t D) ∧
      ∀ x, x ∈ U ↔ ∃ t ∈ C, (t : Set ι) ⊆ F x := by
  classical
  apply finite_cover_of_local_tests hc hu.isClosed.isCompact (fun t => Disjoint t D)
  intro x hx
  let A := F x \ (D : Set ι)
  let V (i : ι) : Set Branch := {y | i ∈ F y}ᶜ
  have op (i : ι) (_ : i ∈ A) : IsOpen (V i) := (hc i).isClosed.isOpen_compl
  have cover : Uᶜ ⊆ ⋃ i ∈ A, V i := by
    intro y hy
    obtain ⟨i, hi, hi'⟩ := Set.not_subset.mp (h x hx y hy)
    exact Set.mem_iUnion₂.mpr ⟨i, hi, hi'⟩
  obtain ⟨S, hS, hfin, hcover⟩ :=
    hu.isOpen.isClosed_compl.isCompact.elim_finite_subcover_image op cover
  refine ⟨hfin.toFinset, Finset.disjoint_left.mpr fun _ hi => (hS (hfin.mem_toFinset.mp hi)).2,
    fun {_} hi => (hS (hfin.mem_toFinset.mp hi)).1, ?_⟩
  intro y hy
  by_contra hny
  obtain ⟨i, hi, hi'⟩ := Set.mem_iUnion₂.mp (hcover hny)
  exact hi' (hy (hfin.mem_toFinset.mpr hi))

variable {F : Branch → Set ℕ} {U : Set Branch} {D : Finset ℕ}

/-- With no labels available in a clause, only the two constant tests remain. -/
theorem positiveCover_zero_iff : PositiveCover F U D 0 ↔ U = ∅ ∨ U = Set.univ := by
  constructor
  · rintro ⟨C, hadm, hC⟩
    rcases U.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · exact Or.inl h
    obtain ⟨t, ht, _⟩ := (hC x).mp hx
    have hempty := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hadm t ht).1)
    subst t
    exact Or.inr (Set.eq_univ_of_forall fun y => (hC y).mpr ⟨∅, ht, by simp⟩)
  · rintro (rfl | rfl)
    · exact ⟨∅, by simp⟩
    · exact ⟨{∅}, by simp⟩

/-- The precise obstruction to defining one clopen by the remaining positive tests
is an ordered pair crossing from the set to its complement. -/
theorem exists_positiveCover_iff (hc : Continuous (code F)) (hu : IsClopen U) :
    (∃ k, PositiveCover F U D k) ↔ ∀ x ∈ U, ∀ y ∉ U, ¬ F x \ (D : Set ℕ) ⊆ F y := by
  constructor
  · rintro ⟨k, hk⟩ x hx y hy hsub
    obtain ⟨t, _, hd, ht, hU⟩ := (positiveCover_iff hc hu).mp hk x hx
    exact hy (hU y fun {_} hi => hsub ⟨ht hi, Finset.disjoint_left.mp hd hi⟩)
  · intro h
    obtain ⟨C, hd, hC⟩ := finite_tests_of_separation ((continuous_code_iff F).mp hc) hu h
    exact ⟨C.sup Finset.card, C, fun _ ht => ⟨Finset.le_sup (f := Finset.card) ht, hd _ ht⟩, hC⟩

private theorem clopen_separates {x y : Branch} (hne : x ≠ y) :
    ∃ U : Set Branch, IsClopen U ∧ x ∈ U ∧ y ∉ U := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact ⟨(fun z : Branch => z i) ⁻¹' {x i}, (isClopen_discrete _).preimage (continuous_apply i),
    rfl, fun he => hi (Eq.symm he)⟩

/-- Positive generation of all clopens is equivalent to incomparability after erasure. -/
theorem all_positiveCover_iff (hc : Continuous (code F)) (D : Finset ℕ) :
    (∀ U : Set Branch, IsClopen U → ∃ k, PositiveCover F U D k) ↔
      ∀ x y, x ≠ y → ¬ F x \ (D : Set ℕ) ⊆ F y := by
  constructor
  · intro h x y hne
    obtain ⟨U, hu, hx, hy⟩ := clopen_separates hne
    exact (exists_positiveCover_iff hc hu).mp (h U hu) x hx y hy
  · intro h U hu
    apply (exists_positiveCover_iff hc hu).mpr
    exact fun x hx y hy => h x y (fun he => hy (he ▸ hx))

/-- Almost disjointness provides a positive separation witness outside every finite ban. -/
theorem IsFamily.positiveCover {A : Set ℕ} (hf : IsFamily A F) (hc : Continuous (code F))
    (hu : IsClopen U) (D : Finset ℕ) : ∃ k, PositiveCover F U D k := by
  refine (all_positiveCover_iff hc D).mpr ?_ U hu
  intro x y hne hsub
  exact ((hf.infinite x).sdiff D.finite_toSet)
    ((hf.finiteInter x y hne).subset fun _ hi => ⟨hi.1, hsub hi⟩)

/-- Allowing either sign corresponds to using the graph of the characteristic
function as a family of positive labels. Distinct graphs are incomparable. -/
theorem closedEmbedding_iff_signed_tests (hc : Continuous (code F)) :
    IsClosedEmbedding (code F) ↔ ∀ U : Set Branch, IsClopen U →
      ∃ C : Finset (Finset (ℕ × Bool)), ∀ x, x ∈ U ↔
        ∃ t ∈ C, ∀ p ∈ t, code F x p.1 = p.2 := by
  constructor
  · intro he U hu
    let G (x : Branch) : Set (ℕ × Bool) := {p | code F x p.1 = p.2}
    have hg (p : ℕ × Bool) : IsClopen {x | p ∈ G x} :=
      (isClopen_discrete {p.2}).preimage ((continuous_apply p.1).comp hc)
    have sep : ∀ x ∈ U, ∀ y ∉ U, ¬ G x \ ((∅ : Finset (ℕ × Bool)) : Set _) ⊆ G y := by
      intro x hx y hy hsub
      apply hy
      have hyx : y = x := he.injective (funext fun i =>
        hsub (a := (i, code F x i)) ⟨rfl, Finset.notMem_empty _⟩)
      exact hyx ▸ hx
    obtain ⟨C, _, hC⟩ := finite_tests_of_separation hg hu sep
    refine ⟨C, fun x => ?_⟩
    simpa [Set.subset_def, G] using hC x
  · intro h
    apply hc.isClosedEmbedding
    intro x y he
    by_contra hne
    obtain ⟨U, hu, hx, hy⟩ := clopen_separates hne
    obtain ⟨C, hC⟩ := h U hu
    rw [hC x, he, ← hC y] at hx
    exact hy hx

/-- A single finite set of coordinates separates each clopen from its complement.
The set may depend on the clopen, but not on the branches being compared. -/
theorem closedEmbedding_iff_finite_tests (hc : Continuous (code F)) :
    IsClosedEmbedding (code F) ↔ ∀ U : Set Branch, IsClopen U →
      ∃ I : Finset ℕ, ∀ x y, (∀ i ∈ I, code F x i = code F y i) → (x ∈ U ↔ y ∈ U) := by
  constructor
  · intro he U hu
    obtain ⟨C, hC⟩ := (closedEmbedding_iff_signed_tests hc).mp he U hu
    let I := C.biUnion (fun t => t.image Prod.fst)
    have transfer (x y : Branch) (h : ∀ i ∈ I, code F x i = code F y i) (hx : x ∈ U) :
        y ∈ U := by
      obtain ⟨t, ht, hp⟩ := (hC x).mp hx
      refine (hC y).mpr ⟨t, ht, fun p hpt => ?_⟩
      have hi : p.1 ∈ I := Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_image_of_mem _ hpt⟩
      exact (h p.1 hi).symm.trans (hp p hpt)
    exact ⟨I, fun x y h => ⟨transfer x y h, transfer y x fun i hi => (h i hi).symm⟩⟩
  · intro h
    apply hc.isClosedEmbedding
    intro x y he
    by_contra hne
    obtain ⟨U, hu, hx, hy⟩ := clopen_separates hne
    obtain ⟨_, hI⟩ := h U hu
    exact hy ((hI x y fun i _ => congrFun he i).mp hx)

/-- No set of tests on a constant code distinguishes even the two constant branches. -/
theorem constant_not_finite_tests (A : Set ℕ) :
    ¬ ∀ U : Set Branch, IsClopen U → ∃ I : Finset ℕ, ∀ x y,
      (∀ i ∈ I, code (fun _ => A) x i = code (fun _ => A) y i) → (x ∈ U ↔ y ∈ U) := by
  intro h
  have he := (closedEmbedding_iff_finite_tests (F := fun _ => A) continuous_const).mpr h
  have eq : (fun _ : ℕ => true) = (fun _ => false) := he.injective rfl
  exact (by decide : true ≠ false) (congrFun eq 0)

end InfiniteFamilies
