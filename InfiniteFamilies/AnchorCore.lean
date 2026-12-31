import InfiniteFamilies.SpectrumLift

/-!
A finite anchor at the core stage. Replace each missing label of a finite
subset of the center by a tag private to a first-divergence class. The
resulting traces on the anchor have constant size, so compactness bounds
the total stock of replacement tags.
-/

namespace InfiniteFamilies

/-- A compact parametrization of finite sets of the same size uses only
finitely many labels, even if the ambient label set is infinite. -/
theorem finite_union_of_constant_ncard {R : Branch → Set ℕ} (hc : ClopenTests R)
    (hf : ∀ x, (R x).Finite) {n : ℕ} (hsize : ∀ x, (R x).ncard = n) :
    (⋃ x, R x).Finite := by
  let V (x : Branch) := ⋂ i ∈ R x, {y | i ∈ R y}
  have op (x) : IsOpen (V x) := (hf x).isOpen_biInter (fun i _ => (hc i).isOpen)
  have cover : Set.univ ⊆ ⋃ x, V x := fun y _ =>
    Set.mem_iUnion.mpr ⟨y, Set.mem_iInter₂.mpr fun _ hi => hi⟩
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover V op cover
  apply (I.finite_toSet.biUnion (t := R) (fun x _ => hf x)).subset
  intro i hi
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hi
  obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ y))
  have sub : R x ⊆ R y := fun j hj => Set.mem_iInter₂.mp hxy j hj
  have eq := Set.eq_of_subset_of_ncard_le sub ((hsize y).trans (hsize x).symm).le (hf y)
  exact Set.mem_iUnion₂.mpr ⟨x, hx, eq.symm ▸ hy⟩

/-- Add a finite anchor without changing cross-class intersections. Its
center trace is the specified set of labels, embedded by the first tag. -/
theorem exists_anchored_core (C : Branch → Set ℕ) (z : Branch)
    (hc : ClopenTests C) (hfin : ∀ x y, x ≠ y → (C x ∩ C y).Finite)
    (L : Set ℕ) (hl : L.Finite) (hs : L ⊆ C z) :
    ∃ (A : Branch → Set ℕ) (W : Set ℕ), ClopenTests A ∧ A z = firstTag '' C z ∧
      (∀ x i, firstTag i ∈ A x ↔ i ∈ C x) ∧
      (∀ x y, x ≠ y → (A x ∩ A y).Finite) ∧
      (∀ x y, x ≠ y → Disjoint (offPath z x) (offPath z y) →
        (A x ∩ A y).ncard = (C x ∩ C y).ncard) ∧
      W.Finite ∧ (∀ x, (A x ∩ W).ncard = L.ncard) ∧ A z ∩ W = firstTag '' L := by
  let P (x : Branch) := L \ C x
  have hP : ClopenTests P := by
    intro i
    by_cases h : i ∈ L
    · simpa [P, h, Set.compl_ofPred] using (hc i).compl
    · simp [P, h, isClopen_empty]
  obtain ⟨Q, hQ, hQz, cell⟩ := exists_cell_tags z P hP
  have q (x : Branch) : (Q x).Finite ∧ (Q x).ncard = (L \ C x).ncard := by
    by_cases hx : x = z
    · rw [hx, hQz, Set.sdiff_eq_empty.mpr hs]
      exact ⟨Set.finite_empty, rfl⟩
    have nd : ¬ Disjoint (offPath z x) (offPath z x) :=
      fun h => (offPath_infinite hx).nonempty.ne_empty (disjoint_self.mp h)
    have hpx : (P x).Finite := hl.sdiff
    simpa only [Set.inter_self] using (cell x x).2 nd (hpx.inter_of_left _)
  let R (x : Branch) := pack (L ∩ C x) (Q x)
  have hR : ClopenTests R := by
    apply tests_pack _ hQ
    intro i
    by_cases h : i ∈ L
    · simpa [h] using hc i
    · simp [h, isClopen_empty]
  have size (x : Branch) : (R x).ncard = L.ncard := by
    have dis : Disjoint (L ∩ C x) (L \ C x) :=
      Set.disjoint_left.mpr fun _ h h' => h'.2 h.2
    unfold R
    rw [pack_card (hl.inter_of_left _) (q x).1, (q x).2,
      ← Set.ncard_union_eq dis (hl.inter_of_left _) hl.sdiff, Set.inter_union_sdiff]
  have total := finite_union_of_constant_ncard hR
    (fun x => pack_finite (hl.inter_of_left _) (q x).1) size
  have stock : (⋃ x, Q x).Finite := by
    apply (total.preimage secondTag.injective.injOn).subset
    intro i hi
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hi
    exact Set.mem_iUnion.mpr ⟨x, (mem_second _ _ _).mpr hx⟩
  let W := pack L (⋃ x, Q x)
  let A (x : Branch) := pack (C x) (Q x)
  have trace (x : Branch) : A x ∩ W = R x := by
    unfold A W
    rw [pack_inter, Set.inter_comm (C x),
      Set.inter_eq_self_of_subset_left (Set.subset_iUnion Q x)]
  refine ⟨A, W, tests_pack hc hQ, by simp [A, hQz, pack], fun _ _ => mem_first _ _ _,
    ?_, ?_, pack_finite hl stock, fun x => by rw [trace, size], ?_⟩
  · intro x y hne
    unfold A
    rw [pack_inter]
    exact pack_finite (hfin x y hne) ((q x).1.inter_of_left _)
  · intro x y hne dis
    unfold A
    rw [pack_inter, (cell x y).1 dis, pack_card (hfin x y hne) Set.finite_empty]
    simp
  · rw [trace]
    unfold R
    rw [Set.inter_eq_self_of_subset_left hs, hQz]
    simp [pack]

end InfiniteFamilies
