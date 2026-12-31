import InfiniteFamilies.Generators

/-! Topological lower bounds for the actual traces of an almost disjoint family. -/

namespace InfiniteFamilies

/-- The external traces themselves, coded in Cantor space before taking subsets. -/
noncomputable def outsidePatterns (F : Branch → Set ℕ) (U : Set Branch) (e : ℕ ↪ ℕ) : Set Branch :=
  (code (fun y => e ⁻¹' F y)) '' Uᶜ

/-- Use on compact families of finite sets. The finiteness condition avoids
counting an infinite support as zero by the convention for Set.ncard. -/
def forcedSizes (K : Set (Set ℕ)) : Set ℕ :=
  {n | ∃ b ∈ closure (maximalPatterns K), ({i | b i = true} : Set ℕ).Finite ∧
    ({i | b i = true} : Set ℕ).ncard = n}

theorem failedTests_iff_outside {F : Branch → Set ℕ} {U : Set Branch} {e : ℕ ↪ ℕ}
    {s : Set ℕ} :
    s ∈ FailedTests F U e ↔ ∃ b ∈ outsidePatterns F U e, s ⊆ {i | b i = true} := by
  constructor
  · rintro ⟨y, hy, hs⟩
    exact ⟨_, ⟨y, hy, rfl⟩, fun i hi => (code_true_iff _ _ _).mpr (hs hi)⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, hs⟩
    exact ⟨y, hy, fun i hi => (code_true_iff _ _ _).mp (hs hi)⟩

theorem outsidePatterns_closed {F : Branch → Set ℕ} {U : Set Branch} (e : ℕ ↪ ℕ)
    (hc : Continuous (code F)) (hu : IsOpen U) : IsClosed (outsidePatterns F U e) := by
  have ht : Continuous (code (fun y => e ⁻¹' F y)) :=
    (continuous_code_iff _).mpr fun i => (continuous_code_iff F).mp hc (e i)
  exact (hu.isClosed_compl.isCompact.image ht).isClosed

/-- Every closed set of external traces generating K contains its maximal
members and all their limits, even when no divisibility is assumed. -/
theorem closure_maximal_subset_outside {F : Branch → Set ℕ} {U : Set Branch}
    (e : ℕ ↪ ℕ) (hc : Continuous (code F)) (hu : IsOpen U) :
    closure (maximalPatterns (FailedTests F U e)) ⊆ outsidePatterns F U e := by
  apply closure_minimal _ (outsidePatterns_closed e hc hu)
  intro b hb
  obtain ⟨c, h, hsub⟩ := failedTests_iff_outside.mp hb.1
  have hcK : {i | c i = true} ∈ FailedTests F U e :=
    failedTests_iff_outside.mpr ⟨c, h, Set.Subset.refl _⟩
  have heq : b = c := funext fun i => Bool.eq_iff_iff.mpr
    ⟨fun hi => hsub hi, fun hi => hb.2 _ hcK hsub hi⟩
  exact heq.symm ▸ h

theorem outsidePatterns_intersection {F : Branch → Set ℕ} {U : Set Branch}
    {e : ℕ ↪ ℕ} {z b : Branch} (hf : IsFamily Set.univ F) (hz : z ∈ U)
    (he : F z = Set.range e) (hb : b ∈ outsidePatterns F U e) :
    ({i | b i = true} : Set ℕ).Finite ∧
      ∃ y ∉ U, (F z ∩ F y).ncard = ({i | b i = true} : Set ℕ).ncard := by
  obtain ⟨y, hy, rfl⟩ := hb
  have hne : z ≠ y := fun h => hy (h ▸ hz)
  have eq : e '' (e ⁻¹' F y) = F z ∩ F y := by
    rw [Set.image_preimage_eq_range_inter, he]
  rw [show {i | code (fun y => e ⁻¹' F y) y i = true} = e ⁻¹' F y from Set.ext
    (code_true_iff _ y)]
  refine ⟨(Set.finite_image_iff e.injective.injOn).mp (eq.symm ▸ hf.finiteInter z y hne),
    y, hy, ?_⟩
  rw [← eq, Set.ncard_image_of_injective _ e.injective]

/-- The lower bound already holds at the distinguished point and across U. -/
theorem forcedSizes_subset_spectrum {F : Branch → Set ℕ} {U : Set Branch}
    {e : ℕ ↪ ℕ} {z : Branch} (hf : IsFamily Set.univ F) (hc : Continuous (code F))
    (hu : IsOpen U) (hz : z ∈ U) (he : F z = Set.range e) :
    forcedSizes (FailedTests F U e) ⊆ spectrum F := by
  rintro _ ⟨b, hb, _, rfl⟩
  obtain ⟨_, y, hy, h⟩ := outsidePatterns_intersection hf hz he
    (closure_maximal_subset_outside e hc hu hb)
  have hne : z ≠ y := fun h => hy (h ▸ hz)
  exact ⟨z, y, hne, hf.finiteInter z y hne, h⟩

/-- No closed realization on Cantor space can have spectrum 0ℕ. -/
theorem spectrum_ne_zero_block {F : Branch → Set ℕ} (hf : IsFamily Set.univ F) :
    spectrum F ≠ Set.range (fun n : ℕ => 0 * n) := by
  have hi : (spectrum F).Infinite := hf.infinite_of_spectrum
    (fun x y hne => ⟨x, y, hne, hf.finiteInter x y hne, rfl⟩)
  intro eq
  rw [eq] at hi
  exact hi ((Set.finite_singleton 0).subset fun _ ⟨n, h⟩ => h ▸ Nat.zero_mul n)

/-- Within a fixed compact hereditary family, the set of necessary sizes
is itself sufficient for a continuous presentation. -/
theorem tracePresentation_iff_forcedSizes (S : Set ℕ) (K : Set (Set ℕ)) :
    TracePresentation S K ↔
      (∅ ∈ K ∧ (∀ s ∈ K, s.Finite) ∧ (∀ s ∈ K, ∀ t : Set ℕ, t ⊆ s → t ∈ K) ∧
        IsClosed {b : Branch | {i | b i = true} ∈ K} ∧ forcedSizes K ⊆ S) := by
  rw [tracePresentation_iff]
  refine and_congr_right fun _ => and_congr_right fun hf =>
    and_congr_right fun _ => and_congr_right fun hc => ⟨?_, ?_⟩
  · rintro h _ ⟨b, hb, _, rfl⟩
    exact h b hb
  · intro h b hb
    have sub : closure (maximalPatterns K) ⊆ {b : Branch | {i | b i = true} ∈ K} :=
      closure_minimal (fun _ ht => ht.1) hc
    exact h ⟨b, hb, hf _ (sub hb), rfl⟩

end InfiniteFamilies
