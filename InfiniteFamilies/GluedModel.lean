import InfiniteFamilies.Split
import InfiniteFamilies.Classification

/-!
Place two almost disjoint models on the two second-bit cylinders. The first
copy already realizes the entire target spectrum. Every point in the second
copy receives W on the first coordinate, so mixed intersection sizes depend
only on W and the first point.
-/

namespace InfiniteFamilies

private theorem glued_first_inter {F G : Branch → Set ℕ} {W : Set ℕ}
    {x y : Branch} (fin : (F x ∩ F y).Finite) :
    (glued F G W (putSecond false x) ∩ glued F G W (putSecond false y)).Finite ∧
    (glued F G W (putSecond false x) ∩ glued F G W (putSecond false y)).ncard =
      (F x ∩ F y).ncard := by
  rw [glued_left, glued_left, pack_inter, Set.empty_inter, pack_card fin Set.finite_empty,
    Set.ncard_empty, Nat.add_zero]
  exact ⟨pack_finite fin Set.finite_empty, rfl⟩

/-- Gluing preserves the exact spectrum when cross overlaps and the
second copy's shifted spectrum have allowed sizes. -/
theorem glued_model {S : Set ℕ} {F G : Branch → Set ℕ} {z : Branch} {e : ℕ ↪ ℕ}
    {W : Set ℕ} (hm : SpectrumModel S F z e) (hg : IsFamily Set.univ G)
    (cg : Continuous (code G)) (hw : W.Finite) (ha : ∀ x, (F x ∩ W).ncard ∈ S)
    (hs : ∀ n ∈ spectrum G, W.ncard + n ∈ S) :
    SpectrumModel S (glued F G W) (putSecond false z) (e.trans firstTag) := by
  obtain ⟨hf, cf, spec, hz, he⟩ := hm
  have mixed (x y : Branch) :
      (glued F G W (putSecond false x) ∩ glued F G W (putSecond true y)).Finite ∧
      (glued F G W (putSecond false x) ∩ glued F G W (putSecond true y)).ncard ∈ S := by
    have hfin := hw.inter_of_right (F x)
    rw [glued_left, glued_right, pack_inter, Set.empty_inter, pack_card hfin Set.finite_empty,
      Set.ncard_empty, Nat.add_zero]
    exact ⟨pack_finite hfin Set.finite_empty, ha x⟩
  have pair (a b : Branch) (hne : a ≠ b) :
      (glued F G W a ∩ glued F G W b).Finite ∧ (glued F G W a ∩ glued F G W b).ncard ∈ S := by
    rcases split_cases a with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      rcases split_cases b with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · have neq : x ≠ y := fun h => hne (congrArg _ h)
      have fin := hf.finiteInter x y neq
      obtain ⟨hfin, card⟩ := glued_first_inter (G := G) (W := W) fin
      rw [card, ← spec]
      exact ⟨hfin, x, y, neq, fin, rfl⟩
    · exact mixed x y
    · rw [Set.inter_comm]
      exact mixed y x
    · have neq : x ≠ y := fun h => hne (congrArg _ h)
      have fin := hg.finiteInter x y neq
      rw [glued_right, glued_right, pack_inter, Set.inter_self, pack_card hw fin]
      exact ⟨pack_finite hw fin, hs _ ⟨x, y, neq, fin, rfl⟩⟩
  have fam : IsFamily Set.univ (glued F G W) := by
    refine ⟨fun _ => Set.subset_univ _, fun a => ?_, fun a b h => (pair a b h).1⟩
    rcases split_cases a with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [glued_left]
      exact ((hf.infinite x).image firstTag.injective.injOn).mono Set.subset_union_left
    · rw [glued_right]
      exact ((hg.infinite x).image secondTag.injective.injOn).mono Set.subset_union_right
  have cont := continuous_glued W cf.continuous cg
  refine ⟨fam, fam.closedEmbedding_iff.mpr ((continuous_code_iff _).mp cont),
    Set.Subset.antisymm ?_ ?_, hz, ?_⟩
  · rintro _ ⟨a, b, hne, _, rfl⟩
    exact (pair a b hne).2
  · rw [← spec]
    rintro _ ⟨x, y, hne, fin, rfl⟩
    have ne : putSecond false x ≠ putSecond false y := by
      intro h
      exact hne (by simpa only [dropSecond_putSecond] using congrArg dropSecond h)
    exact ⟨putSecond false x, putSecond false y, ne, glued_first_inter fin⟩
  · rw [glued_left, he]
    simp [pack, Set.range_comp]

private theorem preimage_first_pack (e : ℕ ↪ ℕ) (A B : Set ℕ) :
    (e.trans firstTag) ⁻¹' pack A B = e ⁻¹' A :=
  Set.ext fun _ => mem_first _ _ _

/-- If the new constant trace is contained in an old outside trace, taking
the downward closure of the traces gives exactly the original failed tests. -/
theorem glued_failed_tests {F G : Branch → Set ℕ} {z : Branch} {e : ℕ ↪ ℕ}
    {W : Set ℕ} (he : F z = Set.range e)
    (ha : ∃ y : Branch, y 0 ≠ false ∧ F z ∩ W ⊆ F y) :
    FailedTests (glued F G W) {x | x 0 = false} (e.trans firstTag) =
      FailedTests F {x | x 0 = false} e := by
  apply Set.Subset.antisymm
  · rintro t ⟨b, hb, ht⟩
    rcases split_cases b with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [glued_left, preimage_first_pack] at ht
      exact ⟨x, hb, ht⟩
    · rw [glued_right, preimage_first_pack] at ht
      obtain ⟨y, hy, hm⟩ := ha
      rw [he] at hm
      exact ⟨y, hy, fun i hi => hm ⟨Set.mem_range_self i, ht hi⟩⟩
  · rintro t ⟨x, hx, ht⟩
    exact ⟨putSecond false x, hx, by rwa [glued_left, preimage_first_pack]⟩

/-- If the new constant trace itself occurred outside, even the raw outside
patterns stay unchanged. -/
theorem glued_outsidePatterns {F G : Branch → Set ℕ} {e : ℕ ↪ ℕ} {W : Set ℕ}
    (ha : ∃ y : Branch, y 0 ≠ false ∧ e ⁻¹' W = e ⁻¹' F y) :
    outsidePatterns (glued F G W) {x | x 0 = false} (e.trans firstTag) =
      outsidePatterns F {x | x 0 = false} e := by
  have eq (x y : Branch)
      (h : (e.trans firstTag) ⁻¹' glued F G W x = e ⁻¹' F y) :
      code (fun b => e ⁻¹' F b) y = code (fun b => (e.trans firstTag) ⁻¹' glued F G W b) x := by
    refine funext fun i => Bool.eq_iff_iff.mpr ?_
    rw [code_true_iff, code_true_iff, h]
  apply Set.Subset.antisymm
  · rintro _ ⟨b, hb, rfl⟩
    rcases split_cases b with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨x, hb, eq _ _ (by rw [glued_left, preimage_first_pack])⟩
    · obtain ⟨y, hy, hm⟩ := ha
      exact ⟨y, hy, eq _ _ (by rwa [glued_right, preimage_first_pack])⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨putSecond false x, hx, (eq _ _ (by rw [glued_left, preimage_first_pack])).symm⟩

end InfiniteFamilies
