import InfiniteFamilies.Outside
import InfiniteFamilies.DeltaRoot
import InfiniteFamilies.LocalObstruction

/-! A local unbounded width law imposes a stronger condition than the
existence of some small external trace. The missing labels must support a
limit of arbitrarily large maximal members of the failed-test family. -/

namespace InfiniteFamilies

/-- Keep only maximal patterns with at least N labels, before taking closure. -/
def largeMaximalPatterns (K : Set (Set ℕ)) (N : ℕ) : Set Branch :=
  {b ∈ maximalPatterns K | N ≤ ({i | b i = true} : Set ℕ).ncard}

variable {F : Branch → Set ℕ} {U : Set Branch} {z : Branch}
  {E e : ℕ ↪ ℕ} {w : ℕ → ℕ}

/-- E lists all center labels. The width law need only use e, which may
omit some. Every large-size cutoff admits a limit missing all listed labels. -/
theorem unbounded_maximal_limit (hf : IsFamily Set.univ F) (hc : Continuous (code F))
    (hu : IsClopen U) (hz : z ∈ U) (hne : U ≠ Set.univ) (hE : F z = Set.range E)
    (hw : Monotone w) (unbounded : ¬ ∃ M, ∀ i, w i ≤ M)
    (hit : ∀ D k, Hits (certificateEdges F U z k) D ↔ ∀ i, w i ≤ k → e i ∈ D) (N : ℕ) :
    ∃ y ∉ U, code (fun x => E ⁻¹' F x) y ∈
      closure (largeMaximalPatterns (FailedTests F U E) N) ∧
      F z ∩ F y ⊆ F z \ Set.range e := by
  let X := closure (largeMaximalPatterns (FailedTests F U E) N)
  let V (i : ℕ) := ⋃ j : ℕ, ⋃ (_ : E j = e i), {b : Branch | b j = true}
  have op (i : ℕ) : IsOpen (V i) := isOpen_iUnion fun j => isOpen_iUnion fun _ =>
    ((isClopen_discrete {true}).preimage
      (show Continuous (fun b : Branch => b j) from continuous_apply j)).isOpen
  have sub : X ⊆ outsidePatterns F U E :=
    (closure_mono (show largeMaximalPatterns (FailedTests F U E) N ⊆
      maximalPatterns (FailedTests F U E) from fun _ h => h.1)).trans
        (closure_maximal_subset_outside E hc hu.isOpen)
  by_contra hn
  have cover : X ⊆ ⋃ i, V i := by
    intro b hb
    obtain ⟨y, hy, rfl⟩ := sub hb
    by_contra hm
    apply hn
    refine ⟨y, hy, hb, fun j hj => ⟨hj.1, ?_⟩⟩
    rintro ⟨i, hi⟩
    obtain ⟨k, hk⟩ := hE ▸ hj.1
    apply hm
    refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion₂.mpr ⟨k, hk.trans hi.symm, ?_⟩⟩
    exact (code_true_iff _ _ _).mpr (show E k ∈ F y by rw [hk]; exact hj.2)
  have compact : IsCompact X := isClosed_closure.isCompact
  obtain ⟨I, hI⟩ := compact.elim_finite_subcover V op cover
  obtain ⟨_, fin, _, closed⟩ := failedTests_properties hf hc hu hz hne hE
  refine unbounded (bounded_of_large_hits hf hz I N ?_ hw hit)
  intro y hy hlarge
  have test : E ⁻¹' F y ∈ FailedTests F U E := ⟨y, hy, Set.Subset.refl _⟩
  obtain ⟨b, hb, hsub⟩ := exists_maximal_pattern closed test
  have hcard : N ≤ (E ⁻¹' F y).ncard := by
    rw [← Set.ncard_image_of_injective _ E.injective, Set.image_preimage_eq_range_inter, ← hE]
    exact hlarge
  have hbX : b ∈ X :=
    subset_closure ⟨hb, hcard.trans (Set.ncard_le_ncard hsub (fin _ hb.1))⟩
  obtain ⟨i, hi, hV⟩ := Set.mem_iUnion₂.mp (hI hbX)
  obtain ⟨k, hk, hbk⟩ := Set.mem_iUnion₂.mp hV
  obtain ⟨y', hy', hext⟩ := hb.1
  refine ⟨y', hy', ?_, i, hi, hk ▸ (show E k ∈ F y' from hext hbk)⟩
  intro j hj
  obtain ⟨l, hl⟩ := hE ▸ hj.1
  have hly : E l ∈ F y := hl.symm ▸ hj.2
  exact hl ▸ (show E l ∈ F y' from hext (hsub hly))

/-- At the optimal omission budget all the missing labels, and precisely
those labels, form a limit of maximal members above every size cutoff. -/
theorem optimal_omissions_limit (hf : IsFamily Set.univ F) (hc : Continuous (code F))
    (hu : IsClopen U) (hz : z ∈ U) (hne : U ≠ Set.univ) (hE : F z = Set.range E)
    (hw : Monotone w) (unbounded : ¬ ∃ M, ∀ i, w i ≤ M)
    (hit : ∀ D k, Hits (certificateEdges F U z k) D ↔ ∀ i, w i ≤ k → e i ∈ D)
    (fin : (F z \ Set.range e).Finite)
    (small : ∀ n ∈ spectrum F, (F z \ Set.range e).ncard ≤ n) (N : ℕ) :
    (E ⁻¹' (F z \ Set.range e)).boolIndicator ∈
      closure (largeMaximalPatterns (FailedTests F U E) N) := by
  obtain ⟨y, hy, hb, sub⟩ :=
    unbounded_maximal_limit hf hc hu hz hne hE hw unbounded hit N
  have ne : z ≠ y := fun h => hy (h ▸ hz)
  have eq := Set.eq_of_subset_of_ncard_le sub
    (small _ ⟨z, y, ne, hf.finiteInter z y ne, rfl⟩) fin
  have heq : (E ⁻¹' (F z \ Set.range e)).boolIndicator = code (fun x => E ⁻¹' F x) y := by
    refine funext fun i => Bool.eq_iff_iff.mpr ?_
    rw [← Set.mem_iff_boolIndicator, code_true_iff, ← eq]
    exact ⟨fun h => h.2, fun h => ⟨by rw [hE]; exact Set.mem_range_self _, h⟩⟩
  exact heq.symm ▸ hb

/-- With a full enumeration, arbitrarily large maximal failures escape
every finite window simultaneously. -/
theorem unbounded_full_escape (hf : IsFamily Set.univ F) (hc : Continuous (code F))
    (hu : IsClopen U) (hz : z ∈ U) (hne : U ≠ Set.univ) (he : F z = Set.range e)
    (hw : Monotone w) (unbounded : ¬ ∃ M, ∀ i, w i ≤ M)
    (hit : ∀ D k, Hits (certificateEdges F U z k) D ↔ ∀ i, w i ≤ k → e i ∈ D)
    (N : ℕ) (D : Finset ℕ) :
    ∃ b ∈ maximalPatterns (FailedTests F U e), N ≤ ({i | b i = true} : Set ℕ).ncard ∧
      ∀ i ∈ D, b i = false := by
  have h := optimal_omissions_limit hf hc hu hz hne he hw unbounded hit
    (by rw [he, Set.sdiff_self]; exact Set.finite_empty)
    (by rw [he, Set.sdiff_self, Set.ncard_empty]; exact fun _ _ => Nat.zero_le _) N
  rw [show F z \ Set.range e = ∅ from Set.sdiff_eq_empty.mpr he.le, Set.preimage_empty] at h
  obtain ⟨b, ⟨hb, hl⟩, agree⟩ :=
    closure_iff_finite_agreement.mp h (D : Set ℕ) D.finite_toSet
  refine ⟨b, hb, hl, fun i hi => ?_⟩
  rw [agree i hi]
  exact Bool.eq_false_iff.mpr fun h => Set.notMem_empty i ((Set.mem_iff_boolIndicator _ _).mpr h)

end InfiniteFamilies
