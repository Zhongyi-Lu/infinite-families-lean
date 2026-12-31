import InfiniteFamilies.TailLayer

/-!
A closed family X can be thickened by bounded layers. For each size m
we may protect a preassigned window [0, g m) against new m-element faces.
The bounds on the layers are chosen before their free coordinates start.
-/

namespace InfiniteFamilies

variable {S : Set ℕ} {X : Set Branch}

/-- Closed layers converging uniformly on finite coordinates to a closed family. -/
theorem closed_approaching_layers (hc : IsClosed X) (Y : ℕ → Set Branch)
    (hy : ∀ n, IsClosed (Y n))
    (agree : ∀ n, ∀ b ∈ Y n, ∃ a ∈ X, ∀ i < n, b i = a i) :
    IsClosed (X ∪ ⋃ n, Y n) := by
  apply isClosed_of_closure_subset
  intro b hb
  by_cases h : b ∈ X
  · exact Or.inl h
  have hn : b ∉ closure X := by rwa [hc.closure_eq]
  rw [closure_iff_finite_agreement] at hn
  push Not at hn
  obtain ⟨D, hd, bad⟩ := hn
  obtain ⟨m, hm⟩ := hd.exists_le
  have hfin := (Set.finite_Iic m).isClosed_biUnion fun i _ => hy i
  have mem : b ∈ closure (⋃ i ∈ Set.Iic m, Y i) := by
    apply closure_iff_finite_agreement.mpr
    intro W hw
    obtain ⟨c, hc', eq⟩ := closure_iff_finite_agreement.mp hb _ (hd.union hw)
    rcases hc' with hx | hx
    · obtain ⟨i, hi, ne⟩ := bad c hx
      exact (ne (eq i (Or.inl hi))).elim
    obtain ⟨n, hy'⟩ := Set.mem_iUnion.mp hx
    have le : n ≤ m := by
      by_contra! lt
      obtain ⟨a, ha, hca⟩ := agree n c hy'
      obtain ⟨i, hi, ne⟩ := bad a ha
      exact ne ((hca i ((hm i hi).trans_lt lt)).symm.trans (eq i (Or.inl hi)))
    exact ⟨c, Set.mem_iUnion₂.mpr ⟨n, le, hy'⟩, fun i hi => eq i (Or.inr hi)⟩
  rw [hfin.closure_eq] at mem
  obtain ⟨n, _, h⟩ := Set.mem_iUnion₂.mp mem
  exact Or.inr (Set.mem_iUnion.mpr ⟨n, h⟩)

/-- Prefixes of patterns in X, represented as finite sets of coordinates. -/
def patternPrefixes (X : Set Branch) (n : ℕ) : Set (Set ℕ) :=
  {A | ∃ a ∈ X, A = {i | i < n ∧ a i = true}}

theorem patternPrefixes_finite (X : Set Branch) (n : ℕ) : (patternPrefixes X n).Finite := by
  apply (Set.finite_Iio n).powerset.subset
  rintro _ ⟨a, _, rfl⟩ i hi
  exact hi.1

/-- At level n, represent every n-coordinate prefix of X. All tests of size
at most n can be appended sufficiently late. A prescribed initial window
of every possible support size still agrees with some member of X on
positive coordinates, even when g is not monotone. -/
theorem exists_protected_layer (hS : S.Infinite) (X : Set Branch) (g : ℕ → ℕ) (n : ℕ) :
    ∃ Y : Set Branch, IsClosed Y ∧
      (∃ M, ∀ b ∈ Y, ({i | b i = true} : Set ℕ).ncard ≤ M) ∧
      (∀ b ∈ Y, ∃ a ∈ X, ∀ i < n, b i = a i) ∧
      (∀ b ∈ Y, ({i | b i = true} : Set ℕ).Finite ∧
        ({i | b i = true} : Set ℕ).ncard ∈ S ∧
        ∀ m ≤ ({i | b i = true} : Set ℕ).ncard, ∃ a ∈ X, ∀ i < g m, b i = true → a i = true) ∧
      ∀ a ∈ X, ∃ d : ℕ, ∀ t : Finset ℕ, t.card ≤ n → (∀ i ∈ t, d ≤ i) →
        ∃ b ∈ Y, {i | i < n ∧ a i = true} ∪ (t : Set ℕ) ⊆ {i | b i = true} := by
  classical
  choose M build using fun A : Set ℕ => exists_delayed_layer hS A n
  let d := fun A => max n ((Finset.range (M A + 1)).sup g)
  have nd (A) : n ≤ d A := le_max_left _ _
  choose Y closed bound valid cover using fun A => build A (d A) (nd A)
  refine ⟨⋃ A ∈ patternPrefixes X n, Y A, (patternPrefixes_finite X n).isClosed_biUnion
    (fun A _ => closed A), ?_, ?_, ?_, ?_⟩
  · obtain ⟨m, hm⟩ := ((patternPrefixes_finite X n).image M).exists_le
    refine ⟨m, fun b hb => ?_⟩
    obtain ⟨A, ha, h⟩ := Set.mem_iUnion₂.mp hb
    exact (bound A b h).trans (hm _ (Set.mem_image_of_mem M ha))
  · intro b hb
    obtain ⟨A, ⟨a, ha, eq⟩, h⟩ := Set.mem_iUnion₂.mp hb
    refine ⟨a, ha, fun i hi => Bool.eq_iff_iff.mpr ?_⟩
    rw [(valid A b h).2.2 i (hi.trans_le (nd A)), eq]
    simp only [Set.mem_ofPred_eq, hi, true_and]
  · intro b hb
    obtain ⟨A, ⟨a, ha, eq⟩, h⟩ := Set.mem_iUnion₂.mp hb
    obtain ⟨hf, hs, agree⟩ := valid A b h
    refine ⟨hf, hs, fun m hm => ⟨a, ha, fun i hi hbi => ?_⟩⟩
    have hl : g m ≤ d A := le_trans (Finset.le_sup
      (f := g) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hm.trans (bound A b h)))))
      (le_max_right _ _)
    have mem := ((agree i (hi.trans_le hl)).mp hbi).2
    rw [eq] at mem
    exact mem.2
  · intro a ha
    let A := {i | i < n ∧ a i = true}
    refine ⟨d A, fun t ht hlate => ?_⟩
    obtain ⟨b, hb, sub⟩ := cover A t ht hlate
    refine ⟨b, Set.mem_iUnion₂.mpr ⟨A, ⟨a, ha, rfl⟩, hb⟩, Set.union_subset ?_ sub⟩
    intro i hi
    exact ((valid A b hb).2.2 i (hi.1.trans_le (nd A))).mpr ⟨hi.1, hi⟩

end InfiniteFamilies
