import InfiniteFamilies.SpectrumPadding
import InfiniteFamilies.Cell
import InfiniteFamilies.Spectrum

/-!
Pad the overlaps inside each first-divergence class. Different classes share
no new tags. In particular every intersection involving z stays unchanged.
-/

namespace InfiniteFamilies

open Topology

/-- Complete the core while keeping an explicit injection carrying all
original labels and their full incidence information into the result. -/
theorem lift_sized_core_embedded {S : Set ℕ} (hS : S.Infinite)
    (T C : Branch → Set ℕ) (a : ℕ ↪ ℕ) (z : Branch)
    (hc : ClopenTests C) (hcenter : C z = Set.range a)
    (htr : ∀ y : Branch, y 0 ≠ false → ∀ i, a i ∈ C y ↔ i ∈ T (fun j => y (j+1)))
    (hfin : ∀ x y, x ≠ y → (C x ∩ C y).Finite)
    (hp : ∀ x y, x ≠ y → Disjoint (offPath z x) (offPath z y) → (C x ∩ C y).ncard ∈ S)
    (hs : ∀ n ∈ S, ∃ y, z ≠ y ∧ (C z ∩ C y).ncard = n) :
    ∃ (F : Branch → Set ℕ) (e : ℕ ↪ ℕ), IsFamily Set.univ F ∧ IsClosedEmbedding (code F) ∧
      spectrum F = S ∧ F z = Set.range e ∧
      (∀ y : Branch, y 0 ≠ false → ∀ i, e i ∈ F y ↔ i ∈ T (fun j => y (j+1))) ∧
      (∀ x, x ≠ z → ∀ D : Finset ℕ, ∃ i ∈ F x, i ∉ D ∧ ∀ y, i ∈ F y → x 0 = y 0) ∧
      ∃ ι : ℕ ↪ ℕ, e = a.trans ι ∧ ∀ x i, ι i ∈ F x ↔ i ∈ C x := by
  let R (x : Branch) := pack (C x) (offPath z x)
  have hR : ClopenTests R := tests_pack hc (offPath_clopen z)
  obtain ⟨P, hP, pad⟩ := exists_spectrum_padding hS R hR
  obtain ⟨Q, hQ, hQz, cell⟩ := exists_cell_tags z P hP
  let F (x : Branch) := pack (R x) (Q x)
  let e := (a.trans firstTag).trans firstTag
  have hzF : F z = Set.range e := by
    simp [F, R, hQz, pack, offPath, hcenter, e, Set.range_comp, Set.image_image]
  have hcont : Continuous (code F) := (continuous_code_iff F).mpr (tests_pack hR hQ)
  have across (x y : Branch) (hne : x ≠ y) (h : Disjoint (offPath z x) (offPath z y)) :
      (F x ∩ F y).Finite ∧ (F x ∩ F y).ncard = (C x ∩ C y).ncard := by
    simp only [F, R, pack_inter, (cell x y).1 h, Set.disjoint_iff_inter_eq_empty.mp h]
    have hf := hfin x y hne
    have hm := pack_finite hf Set.finite_empty
    exact ⟨pack_finite hm Set.finite_empty, by
      rw [pack_card hm Set.finite_empty, pack_card hf Set.finite_empty]
      simp⟩
  have pair (x y : Branch) (hne : x ≠ y) :
      (F x ∩ F y).Finite ∧ (F x ∩ F y).ncard ∈ S := by
    by_cases h : Disjoint (offPath z x) (offPath z y)
    · obtain ⟨hf, eq⟩ := across x y hne h
      exact ⟨hf, eq.symm ▸ hp x y hne h⟩
    have hf : (offPath z x ∩ offPath z y).Finite :=
      (path_finite_inter treeIndex hne).subset fun _ hi => ⟨hi.1.1, hi.2.1⟩
    have hr : (R x ∩ R y).Finite := by
      rw [show R x ∩ R y = _ from pack_inter _ _ _ _]
      exact pack_finite (hfin x y hne) hf
    obtain ⟨hpf, hs'⟩ := pad x y hr
    obtain ⟨hqf, eq⟩ := (cell x y).2 h hpf
    unfold F
    rw [pack_inter, pack_card hr hqf, eq]
    exact ⟨pack_finite hr hqf, hs'⟩
  have sub (x : Branch) : firstTag '' (secondTag '' offPath z x) ⊆ F x := by
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact (mem_first _ _ _).mpr ((mem_second _ _ _).mpr hi)
  have inf (x : Branch) (hx : x ≠ z) : (firstTag '' (secondTag '' offPath z x)).Infinite :=
    ((offPath_infinite hx).image secondTag.injective.injOn).image firstTag.injective.injOn
  have fam : IsFamily Set.univ F := by
    refine ⟨fun _ => Set.subset_univ _, fun x => ?_, fun x y hne => (pair x y hne).1⟩
    by_cases h : x = z
    · rw [h, hzF]
      exact Set.infinite_range_of_injective e.injective
    · exact (inf x h).mono (sub x)
  have extra : ∀ x, x ≠ z → ∀ D : Finset ℕ, ∃ i ∈ F x, i ∉ D ∧ ∀ y, i ∈ F y → x 0 = y 0 := by
    intro x hx D
    obtain ⟨_, ⟨_, ⟨i, hi, rfl⟩, rfl⟩, hD⟩ := (inf x hx).exists_notMem_finset D
    exact ⟨_, sub x ⟨_, ⟨i, hi, rfl⟩, rfl⟩, hD,
      fun _ hy => offPath_side hi ((mem_second _ _ _).mp ((mem_first _ _ _).mp hy))⟩
  have htrace (y : Branch) (hy : y 0 ≠ false) (i : ℕ) :
      e i ∈ F y ↔ i ∈ T (fun j => y (j+1)) :=
    (mem_first _ _ _).trans ((mem_first _ _ _).trans (htr y hy i))
  refine ⟨F, e, fam, fam.closedEmbedding_iff.mpr ((continuous_code_iff F).mp hcont),
    ?_, hzF, htrace, extra, firstTag.trans firstTag, rfl,
    fun _ _ => (mem_first _ _ _).trans (mem_first _ _ _)⟩
  ext m
  constructor
  · rintro ⟨x, y, hne, _, rfl⟩
    exact (pair x y hne).2
  · intro hm
    obtain ⟨y, hne, hcard⟩ := hs m hm
    exact ⟨z, y, hne, (pair z y hne).1, (across z y hne (by simp [offPath])).2.trans hcard⟩

/-- Complete an arbitrary-spectrum core to infinite members without changing
its distinguished member's traces. The same point controls every deletion. -/
theorem lift_sized_core {S : Set ℕ} (hS : S.Infinite)
    (T C : Branch → Set ℕ) (a : ℕ ↪ ℕ) (z : Branch) (hz : z 0 = false)
    (hc : ClopenTests C) (hcenter : C z = Set.range a)
    (htr : ∀ y : Branch, y 0 ≠ false → ∀ i, a i ∈ C y ↔ i ∈ T (fun j => y (j+1)))
    (hfin : ∀ x y, x ≠ y → (C x ∩ C y).Finite)
    (hp : ∀ x y, x ≠ y → Disjoint (offPath z x) (offPath z y) → (C x ∩ C y).ncard ∈ S)
    (hs : ∀ n ∈ S, ∃ y, z ≠ y ∧ (C z ∩ C y).ncard = n) :
    ∃ (F : Branch → Set ℕ) (e : ℕ ↪ ℕ), IsFamily Set.univ F ∧ IsClosedEmbedding (code F) ∧
      spectrum F = S ∧ F z = Set.range e ∧
      (∀ y : Branch, y 0 ≠ false → ∀ i, e i ∈ F y ↔ i ∈ T (fun j => y (j+1))) ∧
      (∀ x, x ≠ z → ∀ D : Finset ℕ, ∃ i ∈ F x, i ∉ D ∧ ∀ y, i ∈ F y → x 0 = y 0) ∧
      ∀ D k, PositiveCover F {x | x 0 = false} D k ↔ ∃ t : Finset ℕ, t.card ≤ k ∧
        (∀ i ∈ t, e i ∉ D) ∧ ∀ b, ¬ (t : Set ℕ) ⊆ T b := by
  obtain ⟨F, e, hf, emb, spec, he, tr, extra, _⟩ :=
    lift_sized_core_embedded hS T C a z hc hcenter htr hfin hp hs
  exact ⟨F, e, hf, emb, spec, he, tr, extra,
    positiveCover_of_center T F e z hz emb.continuous he tr extra⟩

end InfiniteFamilies
