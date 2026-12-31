import InfiniteFamilies.Maximal

/-! Which cardinalities are needed to generate a hereditary family by compact traces? -/

namespace InfiniteFamilies

/-- The allowed sizes constrain the generators, not their subsets.
In particular the empty set need not itself appear as a trace. -/
def TracePresentation (S : Set ℕ) (K : Set (Set ℕ)) : Prop :=
  ∃ T : Branch → Set ℕ, ClopenTests T ∧ (∀ b, (T b).Finite) ∧
    (∀ b, (T b).ncard ∈ S) ∧ ∀ s, s ∈ K ↔ ∃ b, s ⊆ T b

/- Intersect a generator with an arbitrary pattern. This continuous map of two
Cantor spaces has the entire downward closure as its compact image. -/
private theorem closed_downward_image {T : Branch → Set ℕ} (hc : ClopenTests T)
    {K : Set (Set ℕ)} (hK : ∀ s, s ∈ K ↔ ∃ b, s ⊆ T b) :
    IsClosed {b : Branch | {i | b i = true} ∈ K} := by
  let mask (p : Branch × Branch) : Branch := fun i => code T p.1 i && p.2 i
  have cont : Continuous mask := by
    have ht := (continuous_code_iff T).mpr hc
    refine continuous_pi fun i => ?_
    exact (continuous_of_discreteTopology (f := fun z : Bool × Bool => z.1 && z.2)).comp
      (((continuous_apply i).comp (ht.comp continuous_fst)).prodMk
        ((continuous_apply i).comp continuous_snd))
  have eq : {b : Branch | {i | b i = true} ∈ K} = Set.range mask := by
    ext b
    rw [Set.mem_ofPred, hK]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨(y, b), funext fun i => Bool.eq_iff_iff.mpr ?_⟩
      change (code T y i && b i) = true ↔ b i = true
      rw [Bool.and_eq_true, code_true_iff]
      exact ⟨And.right, fun hi => ⟨hy hi, hi⟩⟩
    · rintro ⟨⟨y, b⟩, rfl⟩
      refine ⟨y, fun i hi => ?_⟩
      change (code T y i && b i) = true at hi
      rw [Bool.and_eq_true, code_true_iff] at hi
      exact hi.1
  rw [eq]
  exact (isCompact_range cont).isClosed

/- Retract onto a closed set of allowed generators containing all maximal
patterns. Keeping the retraction identity lets us prescribe the empty trace. -/
private theorem generate_from_closed {S : Set ℕ} {K : Set (Set ℕ)}
    (hd : ∀ s ∈ K, ∀ t : Set ℕ, t ⊆ s → t ∈ K)
    (hc : IsClosed {b : Branch | {i | b i = true} ∈ K})
    {X : Set Branch} (closed : IsClosed X) (hne : X.Nonempty) (sub : maximalPatterns K ⊆ X)
    (valid : ∀ b ∈ X, {i | b i = true} ∈ K ∧ ({i | b i = true} : Set ℕ).Finite ∧
      ({i | b i = true} : Set ℕ).ncard ∈ S) :
    ∃ T : Branch → Set ℕ, ClopenTests T ∧ (∀ b, (T b).Finite) ∧ (∀ b, (T b).ncard ∈ S) ∧
      (∀ b ∈ X, T b = {i | b i = true}) ∧ ∀ s, s ∈ K ↔ ∃ b, s ⊆ T b := by
  obtain ⟨f, fix, range, cont⟩ :=
    PiNat.exists_retraction_of_isClosed (E := fun _ => Bool) closed hne
  let T (b : Branch) : Set ℕ := {i | f b i = true}
  have good (b : Branch) : T b ∈ K ∧ (T b).Finite ∧ (T b).ncard ∈ S :=
    valid _ (range ▸ Set.mem_range_self b)
  have exact_on (b : Branch) (hb : b ∈ X) : T b = {i | b i = true} := by
    unfold T
    rw [fix b hb]
  refine ⟨T, fun i => (isClopen_discrete {true}).preimage ((continuous_apply i).comp cont),
    fun b => (good b).2.1, fun b => (good b).2.2, exact_on, fun s => ⟨?_, ?_⟩⟩
  · intro hs
    obtain ⟨b, hb, hsub⟩ := exists_maximal_pattern hc hs
    exact ⟨b, by rw [exact_on b (sub hb)]; exact hsub⟩
  · rintro ⟨b, hb⟩
    exact hd _ (good b).1 _ hb

/-- The closure of the maximal patterns is the least compact set of generators.
It suffices to check the allowed sizes on that closure. -/
theorem tracePresentation_iff (S : Set ℕ) (K : Set (Set ℕ)) :
    TracePresentation S K ↔
      (∅ ∈ K ∧ (∀ s ∈ K, s.Finite) ∧ (∀ s ∈ K, ∀ t : Set ℕ, t ⊆ s → t ∈ K) ∧
        IsClosed {b : Branch | {i | b i = true} ∈ K} ∧
        ∀ b ∈ closure (maximalPatterns K), ({i | b i = true} : Set ℕ).ncard ∈ S) := by
  constructor
  · rintro ⟨T, hc, hf, hs, hK⟩
    refine ⟨(hK _).mpr ⟨fun _ => false, Set.empty_subset _⟩, ?_, ?_,
      closed_downward_image hc hK, ?_⟩
    · intro s h
      obtain ⟨b, hb⟩ := (hK s).mp h
      exact (hf b).subset hb
    · intro s h t ht
      obtain ⟨b, hb⟩ := (hK s).mp h
      exact (hK t).mpr ⟨b, ht.trans hb⟩
    · have sub : maximalPatterns K ⊆ Set.range (code T) := by
        intro b hb
        obtain ⟨x, hx⟩ := (hK _).mp hb.1
        have hxK : T x ∈ K := (hK _).mpr ⟨x, Set.Subset.refl _⟩
        have eq := Set.Subset.antisymm hx (hb.2 _ hxK hx)
        refine ⟨x, funext fun i => Bool.eq_iff_iff.mpr ?_⟩
        rw [code_true_iff, ← eq]
        rfl
      intro b hb
      have closed := (isCompact_range ((continuous_code_iff T).mpr hc)).isClosed
      obtain ⟨x, rfl⟩ := closure_minimal sub closed hb
      rw [show {i | code T x i = true} = T x from Set.ext (code_true_iff T x)]
      exact hs x
  · rintro ⟨he, hf, hd, hc, hp⟩
    obtain ⟨b, hb, _⟩ := exists_maximal_pattern hc he
    have inK : closure (maximalPatterns K) ⊆ {b : Branch | {i | b i = true} ∈ K} :=
      closure_minimal (fun _ h => h.1) hc
    obtain ⟨T, hT, fin, sizes, _, hK⟩ :=
      generate_from_closed hd hc isClosed_closure ⟨b, subset_closure hb⟩ subset_closure
        (fun t ht => ⟨inK ht, hf _ (inK ht), hp t ht⟩)
    exact ⟨T, hT, fin, sizes, hK⟩

/-- When zero is allowed, adjoin the empty pattern to the compact generator set. -/
theorem TracePresentation.with_empty {S : Set ℕ} {K : Set (Set ℕ)} (h : TracePresentation S K)
    (h0 : 0 ∈ S) :
    ∃ T : Branch → Set ℕ, ClopenTests T ∧ (∀ b, (T b).Finite) ∧ (∀ b, (T b).ncard ∈ S) ∧
      ∅ ∈ Set.range T ∧ ∀ s, s ∈ K ↔ ∃ b, s ⊆ T b := by
  obtain ⟨he, hf, hd, hc, hp⟩ := (tracePresentation_iff S K).mp h
  let z : Branch := fun _ => false
  let X := insert z (closure (maximalPatterns K))
  have hz : z ∈ X := Set.mem_insert _ _
  have inK : closure (maximalPatterns K) ⊆ {b : Branch | {i | b i = true} ∈ K} :=
    closure_minimal (fun _ h => h.1) hc
  have valid (b : Branch) (hb : b ∈ X) :
      {i | b i = true} ∈ K ∧ ({i | b i = true} : Set ℕ).Finite ∧
        ({i | b i = true} : Set ℕ).ncard ∈ S := by
    rcases hb with rfl | hb
    · simpa [z] using And.intro he h0
    · exact ⟨inK hb, hf _ (inK hb), hp b hb⟩
  obtain ⟨T, hT, fin, sizes, fix, hK⟩ := generate_from_closed hd hc
    (isClosed_closure.insert z) ⟨z, hz⟩ (fun _ hb => Set.mem_insert_of_mem _ (subset_closure hb)) valid
  exact ⟨T, hT, fin, sizes, ⟨z, by rw [fix z hz]; simp [z]⟩, hK⟩

/-- Parametrize the complement of the target instead of assigning a dummy trace
inside it. This works even when zero is absent from the intersection spectrum. -/
theorem presentation_of_spectrum {F : Branch → Set ℕ} {U : Set Branch} {z : Branch}
    {e : ℕ ↪ ℕ} (hf : IsFamily Set.univ F) (hc : Continuous (code F))
    (hu : IsClopen U) (hz : z ∈ U) (hne : U ≠ Set.univ) (he : F z = Set.range e) :
    TracePresentation (spectrum F) (FailedTests F U e) := by
  obtain ⟨f, fix, range, cont⟩ := PiNat.exists_retraction_of_isClosed (E := fun _ => Bool)
    hu.isOpen.isClosed_compl (Set.nonempty_compl.mpr hne)
  let T (b : Branch) := e ⁻¹' F (f b)
  have outside (b : Branch) : f b ∉ U :=
    show f b ∈ Uᶜ from range ▸ Set.mem_range_self b
  have good (b : Branch) : (T b).Finite ∧ (T b).ncard ∈ spectrum F := by
    have hne' : z ≠ f b := fun eq => outside b (eq ▸ hz)
    have eq : e '' T b = F z ∩ F (f b) := by
      unfold T
      rw [Set.image_preimage_eq_range_inter, he]
    have fin := hf.finiteInter z (f b) hne'
    refine ⟨(Set.finite_image_iff e.injective.injOn).mp (eq.symm ▸ fin),
      z, f b, hne', fin, ?_⟩
    rw [← eq, Set.ncard_image_of_injective _ e.injective]
  refine ⟨T, fun i => ((continuous_code_iff F).mp hc (e i)).preimage cont,
    fun b => (good b).1, fun b => (good b).2, fun s => ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy, hs⟩
    exact ⟨y, by unfold T; rw [fix y hy]; exact hs⟩
  · rintro ⟨b, hb⟩
    exact ⟨f b, outside b, hb⟩

end InfiniteFamilies
