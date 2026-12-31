import InfiniteFamilies.Generators

/-! A compact hereditary family whose maximal patterns all have size d,
but whose continuous generators must also include a singleton. -/

namespace InfiniteFamilies

open Filter Topology

/-- The common centre 0 and the nth consecutive block of d-1 positive labels. -/
def blockPetal (d n : ℕ) : Set ℕ :=
  insert 0 (↑(Finset.Ico (n * (d - 1) + 1) (n * (d - 1) + d)) : Set ℕ)

/-- The downward closure of the petals. -/
def blockStar (d : ℕ) : Set (Set ℕ) := {s | ∃ n, s ⊆ blockPetal d n}

private theorem petal_finite (d n : ℕ) : (blockPetal d n).Finite :=
  (Finset.finite_toSet _).insert _

private theorem petal_size {d : ℕ} (hd : 2 ≤ d) (n : ℕ) : (blockPetal d n).ncard = d := by
  unfold blockPetal
  rw [Set.ncard_insert_of_notMem (by simp) (Finset.finite_toSet _),
    Set.ncard_coe_finset, Nat.card_Ico]
  omega

private theorem petal_maximal {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    (blockPetal d n).boolIndicator ∈ maximalPatterns (blockStar d) := by
  have eq : {i | (blockPetal d n).boolIndicator i = true} = blockPetal d n :=
    (blockPetal d n).preimage_boolIndicator_true
  unfold maximalPatterns
  rw [Set.mem_ofPred_eq, eq]
  refine ⟨⟨n, Set.Subset.refl _⟩, ?_⟩
  rintro t ⟨m, hm⟩ ht
  have he := Set.eq_of_subset_of_ncard_le (ht.trans hm)
    (by rw [petal_size hd, petal_size hd]) (petal_finite d m)
  exact hm.trans he.ge

private theorem petals_tendsto {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun n => (blockPetal d n).boolIndicator) atTop (𝓝 ({0} : Set ℕ).boolIndicator) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with n hn
  have hlt : i < n * (d - 1) := hn.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  rw [Bool.eq_iff_iff, ← Set.mem_iff_boolIndicator, ← Set.mem_iff_boolIndicator]
  simp [blockPetal, show ¬ n * (d - 1) + 1 ≤ i by omega]

private theorem centre_limit {d : ℕ} (hd : 2 ≤ d) :
    ({0} : Set ℕ).boolIndicator ∈ closure (maximalPatterns (blockStar d)) :=
  mem_closure_of_tendsto (petals_tendsto hd) (Eventually.of_forall (petal_maximal hd))

/-- A continuous family generates the star using sizes from S exactly when
S allows both the petals and their limit. No empty generator is required. -/
theorem blockStar_presentation_iff {d : ℕ} (hd : 2 ≤ d) (S : Set ℕ) :
    TracePresentation S (blockStar d) ↔ 1 ∈ S ∧ d ∈ S := by
  constructor
  · intro h
    have sizes := ((tracePresentation_iff _ _).mp h).2.2.2.2
    have one := sizes _ (centre_limit hd)
    have full := sizes _ (subset_closure (petal_maximal hd 0))
    rw [show {i | ({0} : Set ℕ).boolIndicator i = true} = ({0} : Set ℕ) from
      Set.preimage_boolIndicator_true _, Set.ncard_singleton] at one
    rw [show {i | (blockPetal d 0).boolIndicator i = true} = blockPetal d 0 from
      Set.preimage_boolIndicator_true _, petal_size hd] at full
    exact ⟨one, full⟩
  · rintro ⟨one, full⟩
    let X := insert ({0} : Set ℕ).boolIndicator (Set.range fun n => (blockPetal d n).boolIndicator)
    have closed : IsClosed X := (petals_tendsto hd).isCompact_insert_range.isClosed
    obtain ⟨f, fix, range, cont⟩ := PiNat.exists_retraction_of_isClosed (E := fun _ => Bool)
      closed ⟨_, Set.mem_insert _ _⟩
    let T (b : Branch) : Set ℕ := {i | f b i = true}
    have good (b : Branch) : (T b).Finite ∧ (T b).ncard ∈ S ∧ T b ∈ blockStar d := by
      have hb : f b ∈ X := range ▸ Set.mem_range_self b
      rcases hb with hb | ⟨n, hn⟩
      · have eq : T b = {0} := by unfold T; rw [hb]; exact Set.preimage_boolIndicator_true _
        rw [eq, Set.ncard_singleton]
        exact ⟨Set.finite_singleton _, one, 0, Set.singleton_subset_iff.mpr (Set.mem_insert _ _)⟩
      · have eq : T b = blockPetal d n := by
          unfold T
          rw [← hn]
          exact Set.preimage_boolIndicator_true _
        rw [eq, petal_size hd]
        exact ⟨petal_finite _ _, full, n, Set.Subset.refl _⟩
    refine ⟨T, fun i => (isClopen_discrete {true}).preimage ((continuous_apply i).comp cont),
      fun b => (good b).1, fun b => (good b).2.1, fun s => ⟨?_, ?_⟩⟩
    · rintro ⟨n, hn⟩
      have hx : (blockPetal d n).boolIndicator ∈ X :=
        Set.mem_insert_of_mem _ (Set.mem_range_self n)
      refine ⟨(blockPetal d n).boolIndicator, ?_⟩
      unfold T
      rw [fix _ hx]
      exact fun i hi => (Set.mem_iff_boolIndicator _ _).mp (hn hi)
    · rintro ⟨b, hb⟩
      obtain ⟨n, hn⟩ := (good b).2.2
      exact ⟨n, hb.trans hn⟩

/-- Checking divisibility only on maximal members fails for every d ≥ 2. -/
theorem blockStar_obstruction {d : ℕ} (hd : 2 ≤ d) :
    (∅ ∈ blockStar d ∧ (∀ s ∈ blockStar d, s.Finite) ∧
      (∀ s ∈ blockStar d, ∀ t : Set ℕ, t ⊆ s → t ∈ blockStar d) ∧
      IsClosed {b : Branch | {i | b i = true} ∈ blockStar d}) ∧
    (∀ b ∈ maximalPatterns (blockStar d), ({i | b i = true} : Set ℕ).ncard = d) ∧
    ({0} : Set ℕ).boolIndicator ∈ closure (maximalPatterns (blockStar d)) ∧
    ¬ TracePresentation (Set.range (fun n : ℕ => d * n)) (blockStar d) := by
  have pres := (blockStar_presentation_iff hd Set.univ).mpr ⟨Set.mem_univ _, Set.mem_univ _⟩
  obtain ⟨he, hf, hdK, hc, _⟩ := (tracePresentation_iff _ _).mp pres
  refine ⟨⟨he, hf, hdK, hc⟩, ?_, centre_limit hd, ?_⟩
  · rintro b ⟨⟨n, hn⟩, hmax⟩
    rw [Set.Subset.antisymm hn (hmax _ ⟨n, Set.Subset.refl _⟩ hn), petal_size hd]
  · intro h
    obtain ⟨n, hn⟩ := ((blockStar_presentation_iff hd _).mp h).1
    have := Nat.eq_one_of_dvd_one (show d ∣ 1 from ⟨n, hn.symm⟩)
    omega

end InfiniteFamilies
