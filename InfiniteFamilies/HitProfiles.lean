import InfiniteFamilies.BlockerClosure

/-!
Separate three requirements on a growing sequence of hypergraphs: budget
thresholds, closure of the finite transversals under intersections, and
eventual necessity of every vertex. All quantifiers here concern finite
deletions, even when the hypergraphs have infinitely many edges.
-/

namespace InfiniteFamilies

/-- The worst surviving width among all deletions of size at most r. -/
def BudgetMatches (H : ℕ → Set (Finset ℕ)) (w : ℕ → ℕ) : Prop :=
  ∀ r k, (∀ D : Finset ℕ, D.card ≤ r → ¬ Hits (H k) D) ↔ w r ≤ k

/-- At each level, intersecting two finite transversals gives a transversal.
This also holds at levels where no finite transversal exists. -/
def HitMeetClosed (H : ℕ → Set (Finset ℕ)) : Prop :=
  ∀ k D E, Hits (H k) D → Hits (H k) E → Hits (H k) (D ∩ E)

/-- One enumeration, fixed before the width bound and the deletion, gives
the entire finite-transversal family. It need not list every vertex. -/
def OrderedHits (H : ℕ → Set (Finset ℕ)) (w : ℕ → ℕ) (σ : ℕ ↪ ℕ) : Prop :=
  ∀ D k, Hits (H k) D ↔ ∀ i, w i ≤ k → σ i ∈ D

/-- Vertices never forced at any finite width threshold. -/
def unforcedVertices (H : ℕ → Set (Finset ℕ)) : Set ℕ :=
  {i | ∀ k, i ∉ forcedVertices (H k)}

variable {H : ℕ → Set (Finset ℕ)} {w : ℕ → ℕ} {σ : ℕ ↪ ℕ}

theorem forcedVertices_mono (h : Monotone H) :
    Monotone (fun k => forcedVertices (H k)) := by
  intro k l hkl i hi D hd
  exact hi D (fun _ ht => hd _ (h hkl ht))

theorem infinite_forcedVertices {G : Set (Finset ℕ)} (hi : (forcedVertices G).Infinite) :
    forcedVertices G = Set.univ := by
  apply Set.eq_univ_of_forall
  intro i D hD
  exact (hi (D.finite_toSet.subset (fun _ hv => hv D hD))).elim

theorem OrderedHits.meet (h : OrderedHits H w σ) : HitMeetClosed H := by
  intro k D E hd he
  exact (h _ _).mpr fun i hi =>
    Finset.mem_inter.mpr ⟨(h _ _).mp hd i hi, (h _ _).mp he i hi⟩

theorem OrderedHits.forced (h : OrderedHits H w σ) (i : ℕ) :
    σ i ∈ forcedVertices (H (w i)) :=
  fun D hd => (h D _).mp hd i le_rfl

theorem OrderedHits.budget (h : OrderedHits H w σ) (hw : Monotone w) :
    BudgetMatches H w := by
  intro r k
  constructor
  · intro none
    by_contra hn
    apply none ((Finset.range r).image σ)
      (by rw [Finset.card_image_of_injective _ σ.injective, Finset.card_range])
    exact (h _ _).mpr fun i hi => Finset.mem_image_of_mem σ
      (Finset.mem_range.mpr (lt_of_not_ge fun hri => hn ((hw hri).trans hi)))
  · intro hr D hd hit
    have sub : (Finset.range (r+1)).image σ ⊆ D := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact (h _ _).mp hit i ((hw (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans hr)
    have card := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ σ.injective, Finset.card_range] at card
    exact Nat.not_succ_le_self _ (card.trans hd)

/-- For a meet-closed family, the budget law determines the cardinality of
the mandatory set at every level, including the infinite case. -/
theorem BudgetMatches.forced_count (h : BudgetMatches H w) (hm : HitMeetClosed H) (k : ℕ) :
    (forcedVertices (H k)).encard = {i | w i ≤ k}.encard := by
  rcases Set.finite_or_infinite (forcedVertices (H k)) with hf | hi
  · obtain ⟨t, ht⟩ := hf.exists_finset_coe
    have law (D : Finset ℕ) : Hits (H k) D ↔ t ⊆ D := by
      rw [hits_iff_forced_of_meet (hm k), ← ht]
      exact Finset.coe_subset
    have eq : {i | w i ≤ k} = (Finset.range t.card : Set ℕ) := by
      ext i
      change w i ≤ k ↔ i ∈ Finset.range t.card
      rw [← h i k, Finset.mem_range]
      exact ⟨fun hn => lt_of_not_ge fun he => hn t he ((law t).mpr (Finset.Subset.refl t)),
        fun hi D hd hD => hi.not_ge ((Finset.card_le_card ((law D).mp hD)).trans hd)⟩
    rw [eq, ← ht, Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard,
      Finset.card_range]
  · have eq : {i | w i ≤ k} = Set.univ := by
      apply Set.eq_univ_of_forall
      intro i
      exact (h i k).mp fun D _ hD => hi (D.finite_toSet.subset fun _ hv => hv D hD)
    rw [eq, Set.encard_eq_top hi, Set.encard_eq_top Set.infinite_univ]

/-- In the unbounded case the omitted set is intrinsic: every index
strictly beyond a cost cutoff is excluded from its finite initial segment. -/
theorem OrderedHits.range_compl (h : OrderedHits H w σ) (hw : Monotone w)
    (hu : ¬ ∃ M, ∀ i, w i ≤ M) : (Set.range σ)ᶜ = unforcedVertices H := by
  ext j
  constructor
  · intro hj k hf
    obtain ⟨r, hr⟩ : ∃ r, ¬ w r ≤ k := by
      by_contra! hbound
      exact hu ⟨k, hbound⟩
    let D := (Finset.range r).image σ
    have hit : Hits (H k) D := (h D k).mpr fun i hi =>
      Finset.mem_image_of_mem σ (Finset.mem_range.mpr
        (lt_of_not_ge fun hri => hr ((hw hri).trans hi)))
    obtain ⟨i, _, hσ⟩ := Finset.mem_image.mp (hf D hit)
    exact hj ⟨i, hσ⟩
  · rintro hj ⟨i, rfl⟩
    exact hj _ (h.forced i)

end InfiniteFamilies
