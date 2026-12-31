import InfiniteFamilies.Transversal
import InfiniteFamilies.DeltaRoot

/-! Finite transversals recover the upward closure of the topological closure
of a family of finite edges. Singletons in the closure force vertices. -/

namespace InfiniteFamilies

/-- Encode finite hyperedges by characteristic functions in Cantor space. -/
def edgePatterns (H : Set (Finset ℕ)) : Set Branch :=
  {b | ∃ t ∈ H, {i | b i = true} = (t : Set ℕ)}

/-- Vertices in every finite transversal. If no finite transversal exists,
all vertices satisfy this condition vacuously. -/
def forcedVertices (H : Set (Finset ℕ)) : Set ℕ :=
  {i | ∀ D : Finset ℕ, Hits H D → i ∈ D}

/-- Closure under intersections makes the finite transversal family principal
when it is nonempty. In the empty case no finite set contains all vertices. -/
theorem hits_iff_forced_of_meet {H : Set (Finset ℕ)}
    (h : ∀ D E : Finset ℕ, Hits H D → Hits H E → Hits H (D ∩ E)) (D : Finset ℕ) :
    Hits H D ↔ forcedVertices H ⊆ (D : Set ℕ) := by
  classical
  refine ⟨fun hd _ hi => hi D hd, fun hs => ?_⟩
  obtain ⟨i, _, hi⟩ := Set.infinite_univ.exists_notMem_finset D
  have ni : i ∉ forcedVertices H := fun he => hi (hs he)
  have hex : ∃ t, Hits H t := by
    by_contra hn
    exact ni (fun t ht => (hn ⟨t, ht⟩).elim)
  obtain ⟨t, ht⟩ := hex
  have ne : (t.powerset.filter (Hits H)).Nonempty :=
    ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), ht⟩⟩
  obtain ⟨u, hu, hmin⟩ := Finset.exists_minimal ne
  obtain ⟨ut, hit⟩ := Finset.mem_filter.mp hu
  have sub : u ⊆ D := by
    intro j hj
    apply hs
    intro v hv
    have uv : u ∩ v ⊆ u := Finset.inter_subset_left
    have eq : u ⊆ u ∩ v := hmin (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (uv.trans (Finset.mem_powerset.mp ut)), h u v hit hv⟩) uv
    exact (Finset.mem_inter.mp (eq hj)).2
  exact fun e he hd => hit e he (hd.mono_right sub)

variable {H : Set (Finset ℕ)} {D : Finset ℕ}

private theorem pattern_of_edge {t : Finset ℕ} (h : t ∈ H) :
    (t : Set ℕ).boolIndicator ∈ edgePatterns H :=
  ⟨t, h, Set.preimage_boolIndicator_true _⟩

private theorem branch_eq_indicator {b : Branch} {s : Set ℕ} (he : {i | b i = true} = s) :
    b = s.boolIndicator := by
  refine funext fun i => Bool.eq_iff_iff.mpr ?_
  rw [← Set.mem_iff_boolIndicator, ← he]
  rfl

/-- A finite set hits every edge precisely when it also hits every limit edge. -/
theorem hits_iff_edge_closure :
    Hits H D ↔ ∀ b ∈ closure (edgePatterns H), ∃ i ∈ D, b i = true := by
  constructor
  · intro hit b hb
    obtain ⟨a, ⟨t, ht, eq⟩, agree⟩ :=
      closure_iff_finite_agreement.mp hb (D : Set ℕ) D.finite_toSet
    obtain ⟨i, hi, hd⟩ := Finset.not_disjoint_iff.mp (hit t ht)
    have ha : a i = true := (Set.ext_iff.mp eq i).mpr hi
    exact ⟨i, hd, (agree i hd).symm.trans ha⟩
  · intro h t ht
    obtain ⟨i, hi, hb⟩ := h _ (subset_closure (pattern_of_edge ht))
    exact Finset.not_disjoint_iff.mpr ⟨i, (Set.mem_iff_boolIndicator _ _).mpr hb, hi⟩

/-- The sets hitting every finite transversal are exactly the supersets of
supports in the closure of the hypergraph. No rank bound is required. -/
theorem hits_all_finite_transversals_iff (H : Set (Finset ℕ)) (C : Set ℕ) :
    (∀ D : Finset ℕ, Hits H D → ∃ i ∈ D, i ∈ C) ↔
      ∃ b ∈ closure (edgePatterns H), {i | b i = true} ⊆ C := by
  constructor
  · intro h
    by_contra hn
    let V (i : ↥Cᶜ) := {b : Branch | b i.val = true}
    have op (i : ↥Cᶜ) : IsOpen (V i) :=
      ((isClopen_discrete {true}).preimage
        (show Continuous (fun b : Branch => b i.val) from continuous_apply _)).isOpen
    have cover : closure (edgePatterns H) ⊆ ⋃ i, V i := by
      intro b hb
      have bad : ¬ {i | b i = true} ⊆ C := fun hs => hn ⟨b, hb, hs⟩
      obtain ⟨i, hi, hnot⟩ := Set.not_subset.mp bad
      exact Set.mem_iUnion.mpr ⟨⟨i, hnot⟩, hi⟩
    obtain ⟨I, sub⟩ := isClosed_closure.isCompact.elim_finite_subcover V op cover
    have hit : Hits H (I.image Subtype.val) := by
      apply hits_iff_edge_closure.mpr
      intro b hb
      obtain ⟨i, hi, hbi⟩ := Set.mem_iUnion₂.mp (sub hb)
      exact ⟨_, Finset.mem_image_of_mem _ hi, hbi⟩
    obtain ⟨j, hj, hC⟩ := h _ hit
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact i.property hC
  · rintro ⟨b, hb, hsub⟩ D hd
    obtain ⟨i, hi, hbi⟩ := hits_iff_edge_closure.mp hd b hb
    exact ⟨i, hi, hsub hbi⟩

/-- Absence of all finite transversals is detected by the empty limit edge. -/
theorem no_finite_hits_iff_empty_mem_closure (H : Set (Finset ℕ)) :
    (¬ ∃ D : Finset ℕ, Hits H D) ↔
      (∅ : Set ℕ).boolIndicator ∈ closure (edgePatterns H) := by
  constructor
  · intro h
    obtain ⟨b, hb, hs⟩ := (hits_all_finite_transversals_iff H ∅).mp
      (fun D hd => (h ⟨D, hd⟩).elim)
    exact branch_eq_indicator (Set.eq_empty_of_subset_empty hs) ▸ hb
  · rintro h ⟨D, hd⟩
    obtain ⟨i, _, hi⟩ := hits_iff_edge_closure.mp hd _ h
    exact Set.notMem_empty _ ((Set.mem_iff_boolIndicator _ _).mpr hi)

/-- Once a finite transversal exists, a vertex is mandatory exactly when
its singleton is an edge or a limit of edges. -/
theorem mem_forcedVertices_iff_singleton (hne : ∃ D : Finset ℕ, Hits H D) (i : ℕ) :
    i ∈ forcedVertices H ↔
      ({i} : Set ℕ).boolIndicator ∈ closure (edgePatterns H) := by
  constructor
  · intro h
    obtain ⟨b, hb, hs⟩ := (hits_all_finite_transversals_iff H {i}).mp
      (fun D hd => ⟨i, h D hd, Set.mem_singleton _⟩)
    rcases Set.subset_singleton_iff_eq.mp hs with hem | he
    · exact ((no_finite_hits_iff_empty_mem_closure H).mpr
        (branch_eq_indicator hem ▸ hb) hne).elim
    · exact branch_eq_indicator he ▸ hb
  · intro h D hd
    obtain ⟨j, hj, hji⟩ := hits_iff_edge_closure.mp hd _ h
    have eq : j = i := (Set.mem_iff_boolIndicator _ _).mpr hji
    exact eq ▸ hj

open Filter

/-- Every finite limit edge is an edge or the root of a countably infinite
sunflower of distinct edges. This applies even to hypergraphs of unbounded rank. -/
theorem edge_closure_iff_delta_root (H : Set (Finset ℕ)) (s : Finset ℕ) :
    (s : Set ℕ).boolIndicator ∈ closure (edgePatterns H) ↔ s ∈ H ∨
      ∃ f : ℕ → Finset ℕ, Function.Injective f ∧ (∀ n, f n ∈ H) ∧
        ∀ m n, m ≠ n → f m ∩ f n = s := by
  have eq : {i | (s : Set ℕ).boolIndicator i = true} = (s : Set ℕ) :=
    Set.preimage_boolIndicator_true _
  constructor
  · intro h
    by_cases hs : s ∈ H
    · exact Or.inl hs
    have fin (b : Branch) (hb : b ∈ edgePatterns H) : ({i | b i = true} : Set ℕ).Finite := by
      obtain ⟨t, _, ht⟩ := hb
      exact ht.symm ▸ t.finite_toSet
    have bad : (s : Set ℕ).boolIndicator ∉ edgePatterns H := by
      rintro ⟨t, ht, he⟩
      exact hs ((Finset.coe_inj.mp (he.symm.trans eq)) ▸ ht)
    obtain ⟨a, inj, ha, pairs⟩ :=
      delta_root_of_mem_closure fin (eq.symm ▸ s.finite_toSet) h bad
    choose f hf he using fun n => (show ∃ t ∈ H, {i | a n i = true} = (t : Set ℕ) from ha n)
    refine Or.inr ⟨f, ?_, hf, fun m n hmn => Finset.coe_inj.mp ?_⟩
    · intro m n hmn
      apply inj
      rw [branch_eq_indicator (he m), branch_eq_indicator (he n), hmn]
    · rw [Finset.coe_inter, ← he m, ← he n, pairs m n hmn, eq]
  · rintro (h | ⟨f, _, hf, pairs⟩)
    · exact subset_closure (pattern_of_edge h)
    let a : ℕ → Branch := fun n => (f n : Set ℕ).boolIndicator
    have he (n : ℕ) : {i | a n i = true} = (f n : Set ℕ) := Set.preimage_boolIndicator_true _
    have h (m n : ℕ) (hmn : m ≠ n) :
        {i | a m i = true} ∩ {i | a n i = true} = {i | (s : Set ℕ).boolIndicator i = true} := by
      rw [he, he, ← Finset.coe_inter, pairs m n hmn, eq]
    exact mem_closure_of_tendsto (tendsto_delta_root h)
      (Eventually.of_forall fun n => pattern_of_edge (hf n))

/-- The empty edge is an exceptional obstruction to the infinite matching alternative. -/
theorem no_finite_hits_iff_matching (H : Set (Finset ℕ)) :
    (¬ ∃ D : Finset ℕ, Hits H D) ↔ (∅ : Finset ℕ) ∈ H ∨
      ∃ f : ℕ → Finset ℕ, Function.Injective f ∧ (∀ n, f n ∈ H) ∧
        ∀ m n, m ≠ n → Disjoint (f m) (f n) := by
  rw [no_finite_hits_iff_empty_mem_closure]
  simpa only [Finset.coe_empty, Finset.disjoint_iff_inter_eq_empty] using
    edge_closure_iff_delta_root H ∅

/-- A forced label has a singleton edge or infinitely many witnesses with
pairwise disjoint petals. A single private witness only certifies minimality. -/
theorem mem_forcedVertices_iff_delta (hne : ∃ D : Finset ℕ, Hits H D) (i : ℕ) :
    i ∈ forcedVertices H ↔ ({i} : Finset ℕ) ∈ H ∨
      ∃ f : ℕ → Finset ℕ, Function.Injective f ∧ (∀ n, f n ∈ H) ∧
        ∀ m n, m ≠ n → f m ∩ f n = {i} := by
  rw [mem_forcedVertices_iff_singleton hne]
  simpa only [Finset.coe_singleton] using edge_closure_iff_delta_root H {i}

/-- With at least one finite transversal, pairwise intersection stability
is equivalent to having a least finite transversal under inclusion. -/
theorem hits_meet_iff_least (hne : ∃ D : Finset ℕ, Hits H D) :
    (∀ D E : Finset ℕ, Hits H D → Hits H E → Hits H (D ∩ E)) ↔
      ∃ L, IsLeast {D : Finset ℕ | Hits H D} L := by
  constructor
  · intro h
    obtain ⟨D, hd⟩ := hne
    have fin := D.finite_toSet.subset ((hits_iff_forced_of_meet h D).mp hd)
    refine ⟨fin.toFinset, (hits_iff_forced_of_meet h _).mpr ?_, ?_⟩
    · rw [fin.coe_toFinset]
    · intro E he i hi
      exact (hits_iff_forced_of_meet h E).mp he (fin.mem_toFinset.mp hi)
  · rintro ⟨L, hl, hmin⟩ D E hd he t ht hdis
    have sub : L ⊆ D ∩ E := fun _ hi =>
      Finset.mem_inter.mpr ⟨hmin hd hi, hmin he hi⟩
    exact hl t ht (hdis.mono_right sub)

/-- A least finite transversal exists precisely when every edge contains a
forced label, provided a finite transversal is available. -/
theorem least_hits_iff_edge_forced (hne : ∃ D : Finset ℕ, Hits H D) :
    (∃ L, IsLeast {D : Finset ℕ | Hits H D} L) ↔
      ∀ t ∈ H, ∃ i ∈ t, i ∈ forcedVertices H := by
  constructor
  · rintro ⟨L, hl, hmin⟩ t ht
    obtain ⟨i, hi, hiL⟩ := Finset.not_disjoint_iff.mp (hl t ht)
    exact ⟨i, hi, fun _ hd => hmin hd hiL⟩
  · intro h
    apply (hits_meet_iff_least hne).mp
    intro D E hd he t ht
    obtain ⟨i, hi, hf⟩ := h t ht
    exact Finset.not_disjoint_iff.mpr ⟨i, hi, Finset.mem_inter.mpr ⟨hf D hd, hf E he⟩⟩

end InfiniteFamilies
