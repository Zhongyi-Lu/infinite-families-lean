import InfiniteFamilies.TailLink

/-!
Ordered sums of hereditary families, in prefix-first order.
For regular families compare Causey, Studia Math. 236 (2017), Proposition 3.1(ii).
Here a tail test must hold for every bounded-size set beyond one common cutoff.
Neither input needs to be spreading or to contain all singletons.
-/

namespace InfiniteFamilies

/-- A member is an initial block from L followed by a block from G.
The order condition allows either block to be empty. -/
def familyBlockSum (L G : Set (Set ℕ)) : Set (Set ℕ) :=
  {s | ∃ a ∈ L, ∃ b ∈ G, (∀ i ∈ a, ∀ j ∈ b, i < j) ∧ s = a ∪ b}

variable {L G : Set (Set ℕ)}

private theorem closed_block_order :
    IsClosed {p : Branch × Branch | ∀ i, p.1 i = true → ∀ j, p.2 j = true → i < j} := by
  let V (i j : ℕ) : Set (Branch × Branch) := {p | p.1 i = true ∧ p.2 j = true}
  have op (i j) : IsOpen (V i j) := by
    have hi : Continuous (fun p : Branch × Branch => p.1 i) :=
      (continuous_apply i).comp continuous_fst
    have hj : Continuous (fun p : Branch × Branch => p.2 j) :=
      (continuous_apply j).comp continuous_snd
    exact ((isClopen_discrete {true}).isOpen.preimage hi).inter
      ((isClopen_discrete {true}).isOpen.preimage hj)
  have eq : {p : Branch × Branch | ∀ i, p.1 i = true → ∀ j, p.2 j = true → i < j} =
      ⋂ i : ℕ, ⋂ j : ℕ, ⋂ (_ : j ≤ i), (V i j)ᶜ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, V]
    exact ⟨fun h i j hji hh => hji.not_gt (h i hh.1 j hh.2),
      fun h i hi j hj => lt_of_not_ge fun hji => h i j hji ⟨hi, hj⟩⟩
  rw [eq]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_iInter fun _ => (op i j).isClosed_compl

private theorem closed_familyBlockSum
    (hl : IsClosed {b : Branch | {i | b i = true} ∈ L})
    (hg : IsClosed {b : Branch | {i | b i = true} ∈ G}) :
    IsClosed {b : Branch | {i | b i = true} ∈ familyBlockSum L G} := by
  let pairs : Set (Branch × Branch) := {p | ({i | p.1 i = true} ∈ L ∧
    {j | p.2 j = true} ∈ G) ∧ ∀ i, p.1 i = true → ∀ j, p.2 j = true → i < j}
  have hc : IsClosed pairs := ((hl.preimage continuous_fst).inter
    (hg.preimage continuous_snd)).inter closed_block_order
  let join : Branch × Branch → Branch := fun p i => p.1 i || p.2 i
  have hj : Continuous join := by
    apply continuous_pi
    intro i
    have hi : Continuous (fun p : Branch × Branch => p.1 i) :=
      (continuous_apply i).comp continuous_fst
    have hj : Continuous (fun p : Branch × Branch => p.2 i) :=
      (continuous_apply i).comp continuous_snd
    exact (continuous_of_discreteTopology (f := fun p : Bool × Bool => p.1 || p.2)).comp
      (hi.prodMk hj)
  have eq : {b : Branch | {i | b i = true} ∈ familyBlockSum L G} = join '' pairs := by
    ext c
    constructor
    · rintro ⟨a, ha, b, hb, h, e⟩
      refine ⟨(a.boolIndicator, b.boolIndicator), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · change a.boolIndicator ⁻¹' {true} ∈ L
        rwa [Set.preimage_boolIndicator_true]
      · change b.boolIndicator ⁻¹' {true} ∈ G
        rwa [Set.preimage_boolIndicator_true]
      · exact fun i hi j hj => h i ((a.mem_iff_boolIndicator i).mpr hi) j
          ((b.mem_iff_boolIndicator j).mpr hj)
      · funext i
        apply Bool.eq_iff_iff.mpr
        simp only [join, Bool.or_eq_true, ← Set.mem_iff_boolIndicator]
        exact (Set.ext_iff.mp e i).symm
    · rintro ⟨p, hp, rfl⟩
      refine ⟨_, hp.1.1, _, hp.1.2, hp.2, ?_⟩
      ext i
      simp [join]
  rw [eq]
  exact (hc.isCompact.image hj).isClosed

/-- Compact hereditary families of finite sets are closed under ordered sums. -/
theorem familyBlockSum_presentation (hl : TracePresentation Set.univ L)
    (hg : TracePresentation Set.univ G) :
    TracePresentation Set.univ (familyBlockSum L G) := by
  obtain ⟨el, fl, dl, cl, _⟩ := (tracePresentation_iff _ _).mp hl
  obtain ⟨eg, fg, dg, cg, _⟩ := (tracePresentation_iff _ _).mp hg
  refine (tracePresentation_iff _ _).mpr ⟨⟨∅, el, ∅, eg, by simp, by simp⟩,
    ?_, ?_, closed_familyBlockSum cl cg, fun _ _ => Set.mem_univ _⟩
  · rintro _ ⟨a, ha, b, hb, _, rfl⟩
    exact (fl a ha).union (fg b hb)
  · rintro _ ⟨a, ha, b, hb, h, rfl⟩ t ht
    refine ⟨t ∩ a, dl _ ha _ Set.inter_subset_right, t ∩ b, dg _ hb _ Set.inter_subset_right,
      fun i hi j hj => h i hi.2 j hj.2, ?_⟩
    rw [← Set.inter_union_distrib_left, Set.inter_eq_self_of_subset_left ht]

/- Once a prefix is not in L, every point after its last label must
belong to the second block, for every possible block decomposition. -/
private theorem suffix_in_second {u v a b : Set ℕ}
    (hl : TracePresentation Set.univ L) (hu : u ∉ L) (ha : a ∈ L)
    (h : ∀ i ∈ a, ∀ j ∈ b, i < j) (sub : u ⊆ a ∪ b)
    (hv : v ⊆ a ∪ b) (ord : ∀ i ∈ u, ∀ j ∈ v, i ≤ j) : v ⊆ b := by
  intro j hj
  rcases hv hj with hja | hjb
  · exfalso
    apply hu
    apply ((tracePresentation_iff _ _).mp hl).2.2.1 _ ha
    intro i hi
    exact (sub hi).resolve_right fun hib => (ord i hi j hj).not_gt (h j hja i hib)
  · exact hjb

private theorem split_at_first_failure {A : Set ℕ} (hl : TracePresentation Set.univ L)
    (ha : A.Finite) (bad : A ∉ L) :
    ∃ m : ℕ, A ∩ Set.Iio m ∈ L ∧ A ∩ Set.Iic m ∉ L := by
  classical
  obtain ⟨M, hm⟩ := ha.exists_le
  have ex : ∃ m : ℕ, A ∩ Set.Iic m ∉ L :=
    ⟨M, by rwa [Set.inter_eq_self_of_subset_left (show A ⊆ Set.Iic M from fun i hi => hm i hi)]⟩
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
  cases he : Nat.find ex with
  | zero => simpa using ((tracePresentation_iff _ _).mp hl).1
  | succ m =>
    have h : m < Nat.find ex := he.symm ▸ Nat.lt_succ_self m
    rw [show Set.Iio (m+1) = Set.Iic m from Set.ext fun _ => Nat.lt_succ_iff]
    exact not_not.mp (Nat.find_min ex h)

/-- If a tail-extendible set goes beyond the first block, cut it at
the first failing prefix. The entire suffix admits uniform extensions. -/
private theorem split_tailLinks_of_notMem {A : Set ℕ} (hl : TracePresentation Set.univ L)
    (hg : TracePresentation Set.univ G) (ha : A ∈ tailLinks (familyBlockSum L G))
    (bad : A ∉ L) : A ∈ familyBlockSum L (tailLinks G) := by
  obtain ⟨m, hm, fail⟩ := split_at_first_failure hl
    ((tailLinks_properties (familyBlockSum_presentation hl hg)).1 _ ha) bad
  refine ⟨A ∩ Set.Iio m, hm, A ∩ Set.Ici m, ?_, ?_, ?_⟩
  · intro k
    obtain ⟨n, hn⟩ := ha k
    refine ⟨max n m, fun t ht late => ?_⟩
    obtain ⟨a, hla, b, hgb, h, e⟩ :=
      hn t ht (fun i hi => (le_max_left _ _).trans (late i hi))
    apply ((tracePresentation_iff _ _).mp hg).2.2.1 _ hgb
    apply suffix_in_second hl fail hla h
    · rw [← e]
      exact Set.inter_subset_left.trans Set.subset_union_left
    · rw [← e]
      exact Set.union_subset_union_left _ Set.inter_subset_left
    · intro i hi j hj
      have hi' : i ≤ m := hi.2
      rcases hj with hj | hj
      · exact hi'.trans hj.2
      · exact hi'.trans ((le_max_right _ _).trans (late j hj))
  · exact fun _ hi _ hj => lt_of_lt_of_le hi.2 hj.2
  · ext i
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ici, ← and_or_left,
      lt_or_ge, and_true]

private theorem tailLinks_left_of_empty {A : Set ℕ} (hl : TracePresentation Set.univ L)
    (hg : TracePresentation Set.univ G) (ha : A ∈ tailLinks (familyBlockSum L G))
    (empty : ∅ ∉ tailLinks G) : A ∈ tailLinks L := by
  obtain ⟨k, hk⟩ := not_forall.mp empty
  intro r
  obtain ⟨n, hn⟩ := ha (r + k)
  refine ⟨n, fun t ht late => ?_⟩
  by_contra bad
  have fa := (tailLinks_properties (familyBlockSum_presentation hl hg)).1 _ ha
  obtain ⟨M, hm⟩ := (fa.union t.finite_toSet).exists_le
  apply hk
  refine ⟨max M n, fun u hu late' => ?_⟩
  have bound := (Finset.card_union_le t u).trans (Nat.add_le_add ht hu)
  have far : ∀ i ∈ t ∪ u, n ≤ i := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact late i hi
    · exact (le_max_right _ _).trans (late' i hi)
  obtain ⟨a, hla, b, hgb, h, e⟩ := hn (t ∪ u) bound far
  rw [Finset.coe_union, ← Set.union_assoc] at e
  rw [Set.empty_union]
  apply ((tracePresentation_iff _ _).mp hg).2.2.1 _ hgb
  apply suffix_in_second hl bad hla h
  · rw [← e]
    exact Set.subset_union_left
  · rw [← e]
    exact Set.subset_union_right
  · exact fun i hi j hj => (hm i hi).trans ((le_max_left _ _).trans (late' j hj))

private theorem append_tailLinks (hl : TracePresentation Set.univ L) :
    familyBlockSum L (tailLinks G) ⊆ tailLinks (familyBlockSum L G) := by
  rintro _ ⟨a, ha, b, hb, h, rfl⟩ k
  obtain ⟨M, hm⟩ := (((tracePresentation_iff _ _).mp hl).2.1 _ ha).exists_le
  obtain ⟨n, hn⟩ := hb k
  refine ⟨max n (M+1), fun t ht late =>
    ⟨a, ha, b ∪ (t : Set ℕ), hn t ht (fun i hi => (le_max_left _ _).trans (late i hi)), ?_,
      Set.union_assoc _ _ _⟩⟩
  intro i hi j hj
  rcases hj with hj | hj
  · exact h i hi j hj
  · exact lt_of_le_of_lt (hm i hi) ((le_max_right _ _).trans (late j hj))

/-- The tail operator on an ordered block sum. The first term matters
when the right family has no uniform tail at some bounded size. -/
theorem tailLinks_familyBlockSum (hl : TracePresentation Set.univ L)
    (hg : TracePresentation Set.univ G) :
    tailLinks (familyBlockSum L G) = tailLinks L ∪ familyBlockSum L (tailLinks G) := by
  apply Set.Subset.antisymm
  · intro A ha
    by_cases he : ∅ ∈ tailLinks G
    · right
      by_cases h : A ∈ L
      · exact ⟨A, h, ∅, he, by simp, by simp⟩
      · exact split_tailLinks_of_notMem hl hg ha h
    · exact Or.inl (tailLinks_left_of_empty hl hg ha he)
  · refine Set.union_subset ?_ (append_tailLinks hl)
    intro A ha k
    obtain ⟨n, hn⟩ := ha k
    exact ⟨n, fun t ht late => ⟨_, hn t ht late, ∅, ((tracePresentation_iff _ _).mp hg).1,
      by simp, by simp⟩⟩

theorem tailLinks_familyBlockSum_of_nonempty (hl : TracePresentation Set.univ L)
    (hg : TracePresentation Set.univ G) (hne : (tailLinks G).Nonempty) :
    tailLinks (familyBlockSum L G) = familyBlockSum L (tailLinks G) := by
  obtain ⟨b, hb⟩ := hne
  have empty := (tailLinks_properties hg).2.1 _ hb ∅ (Set.empty_subset _)
  rw [tailLinks_familyBlockSum hl hg]
  exact Set.union_eq_self_of_subset_left fun a ha =>
    ⟨a, tailLinks_subset L ha, ∅, empty, by simp, by simp⟩

/-- Any terminal block whose sole surviving face is empty gives a right inverse. -/
theorem tailLinks_familyBlockSum_of_singleton (hl : TracePresentation Set.univ L)
    (hg : TracePresentation Set.univ G) (he : tailLinks G = {∅}) :
    tailLinks (familyBlockSum L G) = L := by
  rw [tailLinks_familyBlockSum_of_nonempty hl hg (by rw [he]; exact Set.singleton_nonempty _), he]
  ext A
  constructor
  · rintro ⟨a, ha, b, hb, _, rfl⟩
    rw [show b = ∅ from hb, Set.union_empty]
    exact ha
  · exact fun h => ⟨A, h, ∅, rfl, by simp, by simp⟩

theorem capacityFamily_presentation (g : ℕ → ℕ) :
    TracePresentation Set.univ (capacityFamily g) := by
  obtain ⟨he, hf, hd, hc⟩ := capacityFamily_properties g
  exact (tracePresentation_iff _ _).mpr ⟨he, hf, hd, hc, fun _ _ => Set.mem_univ _⟩

/-- For arbitrary pointwise capacities, a uniform tail is possible only at
the empty face, and exactly when every bounded sublevel is finite. -/
theorem mem_tailLinks_capacityFamily_iff (g : ℕ → ℕ) (A : Set ℕ) :
    A ∈ tailLinks (capacityFamily g) ↔ A = ∅ ∧ ∀ k, {i | g i < k}.Finite := by
  rw [mem_tailLinks_iff_disjoint_hits (capacityFamily_presentation g)]
  constructor
  · intro h
    constructor
    · apply Set.eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨D, hd, ha⟩ := h (g i + 1)
      exact Set.disjoint_left.mp ha hi (hits_capacity_edges_iff.mp hd i (Nat.lt_succ_self _))
    · intro k
      obtain ⟨D, hd, _⟩ := h k
      exact D.finite_toSet.subset (fun i hi => hits_capacity_edges_iff.mp hd i hi)
  · rintro ⟨rfl, h⟩ k
    obtain ⟨D, hd⟩ := (h k).exists_finset_coe
    refine ⟨D, hits_capacity_edges_iff.mpr fun i hi => ?_, (Set.disjoint_empty _).symm⟩
    exact (Set.ext_iff.mp hd i).mpr hi

/-- Prefix an arbitrary input to a Schreier block (zero-based indexing). -/
def schreierTailSum (L : Set (Set ℕ)) : Set (Set ℕ) :=
  familyBlockSum L (capacityFamily fun i => i+1)

theorem schreierTailSum_presentation (hl : TracePresentation Set.univ L) :
    TracePresentation Set.univ (schreierTailSum L) :=
  familyBlockSum_presentation hl (capacityFamily_presentation _)

/-- Recover a prescribed compact hereditary family from uniform tail extensions. -/
theorem tailLinks_schreierTailSum (hl : TracePresentation Set.univ L) :
    tailLinks (schreierTailSum L) = L := by
  apply tailLinks_familyBlockSum_of_singleton hl (capacityFamily_presentation _)
  ext A
  rw [mem_tailLinks_capacityFamily_iff, Set.mem_singleton_iff]
  exact and_iff_left (fun k => (Set.finite_Iio k).subset
    (fun _ hi => (Nat.lt_succ_self _).trans hi))

/-- The image consists of all compact hereditary families of finite sets,
including the empty family. A zero capacity realizes this last case. -/
theorem tailLinks_range_iff (L : Set (Set ℕ)) :
    (∃ K, TracePresentation Set.univ K ∧ tailLinks K = L) ↔
      (∀ s ∈ L, s.Finite) ∧ (∀ s ∈ L, ∀ t : Set ℕ, t ⊆ s → t ∈ L) ∧
      IsClosed {b : Branch | {i | b i = true} ∈ L} := by
  constructor
  · rintro ⟨K, hp, rfl⟩
    exact tailLinks_properties hp
  · rintro ⟨hf, hd, hc⟩
    rcases L.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · refine ⟨capacityFamily (fun _ => 0), capacityFamily_presentation _, ?_⟩
      apply Set.eq_empty_of_forall_notMem
      intro A h
      have fin := ((mem_tailLinks_capacityFamily_iff _ _).mp h).2 1
      exact Set.infinite_univ (fin.subset (fun _ _ => Nat.zero_lt_one))
    · have hp : TracePresentation Set.univ L := (tracePresentation_iff _ _).mpr
        ⟨hd _ ha ∅ (Set.empty_subset _), hf, hd, hc, fun _ _ => Set.mem_univ _⟩
      exact ⟨schreierTailSum L, schreierTailSum_presentation hp, tailLinks_schreierTailSum hp⟩

end InfiniteFamilies
