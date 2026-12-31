import InfiniteFamilies.AnchorCore
import InfiniteFamilies.Classification

/-!
A finite common anchor meeting every member in a fixed number of labels.
Its trace at the distinguished point can be specified by any single outside
pattern. The other outside patterns and all off-center separators survive.
-/

namespace InfiniteFamilies

open Topology

/-- Realize the exact closed set of external traces and designate one
pattern as the center trace of a finite anchor. Its size is the common
intersection number with the anchor, including at the center. -/
theorem exists_anchored_exact {S : Set ℕ} {X : Set Branch}
    (hS : S.Infinite) (hc : IsClosed X)
    (valid : ∀ b ∈ X,
      ({i | b i = true} : Set ℕ).Finite ∧ ({i | b i = true} : Set ℕ).ncard ∈ S)
    {p : Branch} (hp : p ∈ X) :
    ∃ (F : Branch → Set ℕ) (z : Branch) (e : ℕ ↪ ℕ) (W : Set ℕ),
      SpectrumModel S F z e ∧ outsidePatterns F {x | x 0 = false} e = X ∧ W.Finite ∧
      (∀ x, (F x ∩ W).ncard = ({i | p i = true} : Set ℕ).ncard) ∧
      F z ∩ W = e '' {i | p i = true} ∧
      ∀ x, x ≠ z → ∀ D : Finset ℕ, ∃ i ∈ F x, i ∉ D ∧ ∀ y, i ∈ F y → x 0 = y 0 := by
  obtain ⟨f, _, hr, cont⟩ := PiNat.exists_retraction_of_isClosed
    (E := fun _ => Bool) hc ⟨p, hp⟩
  let T (b : Branch) : Set ℕ := {i | f b i = true}
  have ht : ClopenTests T := fun i =>
    (isClopen_discrete {true}).preimage ((continuous_apply i).comp cont)
  have good (b : Branch) : (T b).Finite ∧ (T b).ncard ∈ S :=
    valid _ (hr ▸ Set.mem_range_self b)
  obtain ⟨C, a, z, hz, hC, hcen, htr, hfin, hpair, hs⟩ :=
    exists_sized_core hS T ht (fun b => (good b).1) (fun b => (good b).2)
  let L := a '' {i | p i = true}
  have sub : L ⊆ C z := by rw [hcen]; exact Set.image_subset_range _ _
  obtain ⟨A, V, hA, hAz, inc, fin, across, hV, size, origin⟩ :=
    exists_anchored_core C z hC hfin L ((valid p hp).1.image a) sub
  have az : A z = Set.range (a.trans firstTag) := by
    rw [hAz, hcen]
    exact (Set.range_comp firstTag a).symm
  have pair (x y : Branch) (hne : x ≠ y) (hd : Disjoint (offPath z x) (offPath z y)) :
      (A x ∩ A y).ncard ∈ S := by
    rw [across x y hne hd]
    exact hpair x y hne hd
  have full (n : ℕ) (hn : n ∈ S) : ∃ y, z ≠ y ∧ (A z ∩ A y).ncard = n := by
    obtain ⟨y, hne, eq⟩ := hs n hn
    exact ⟨y, hne, (across z y hne (by simp [offPath])).trans eq⟩
  obtain ⟨F, e, fam, emb, spec, he, tr, extra, ι, hei, carry⟩ :=
    lift_sized_core_embedded hS T A (a.trans firstTag) z hA az
      (fun y hy i => (inc y (a i)).trans (htr y hy i)) fin pair full
  have liftTrace (x : Branch) : F x ∩ ι '' V = ι '' (A x ∩ V) := by
    ext i
    constructor
    · rintro ⟨h, j, hj, rfl⟩
      exact ⟨j, ⟨(carry x j).mp h, hj⟩, rfl⟩
    · rintro ⟨j, ⟨hj, h⟩, rfl⟩
      exact ⟨(carry x j).mpr hj, j, h, rfl⟩
  refine ⟨F, z, e, ι '' V, ⟨fam, emb, spec, hz, he⟩, ?_, hV.image ι, ?_, ?_, extra⟩
  · have trace (y : Branch) (hy : y 0 ≠ false) :
        code (fun x => e ⁻¹' F x) y = f (fun j => y (j+1)) := by
      refine funext fun i => Bool.eq_iff_iff.mpr ?_
      rw [code_true_iff]
      exact tr y hy i
    rw [← hr]
    apply Set.Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨_, (trace y hy).symm⟩
    · rintro _ ⟨b, rfl⟩
      let y : Branch := fun j => Nat.casesOn j true b
      have hy : y 0 ≠ false := by change true ≠ false; decide
      exact ⟨y, hy, trace y hy⟩
  · intro x
    rw [liftTrace, Set.ncard_image_of_injective _ ι.injective, size]
    exact Set.ncard_image_of_injective _ a.injective
  · rw [liftTrace, origin, hei, Set.image_image]
    unfold L
    rw [Set.image_image]
    rfl

/-- The anchor can be chosen without enlarging the minimal compact family
of external traces. Its center trace agrees with an actual outside member. -/
theorem exists_anchored_minimum {S : Set ℕ} {K : Set (Set ℕ)}
    (hS : S.Infinite) (hp : TracePresentation S K) :
    ∃ (F : Branch → Set ℕ) (z : Branch) (e : ℕ ↪ ℕ) (W : Set ℕ),
      SpectrumModel S F z e ∧ FailedTests F {x | x 0 = false} e = K ∧
      outsidePatterns F {x | x 0 = false} e = closure (maximalPatterns K) ∧
      W.Finite ∧ (∀ x, (F x ∩ W).ncard ∈ S) ∧
      (∃ y : Branch, y 0 ≠ false ∧ F z ∩ W = F z ∩ F y) ∧
      ∀ x, x ≠ z → ∀ D : Finset ℕ, ∃ i ∈ F x, i ∉ D ∧ ∀ y, i ∈ F y → x 0 = y 0 := by
  obtain ⟨he, hf, hd, hc, hs⟩ := (tracePresentation_iff S K).mp hp
  have sub : closure (maximalPatterns K) ⊆ {b : Branch | {i | b i = true} ∈ K} :=
    closure_minimal (fun _ h => h.1) hc
  obtain ⟨b, hb, _⟩ := exists_maximal_pattern hc he
  obtain ⟨F, z, e, W, hm, hx, hw, size, origin, extra⟩ :=
    exists_anchored_exact hS (X := closure (maximalPatterns K)) isClosed_closure
      (fun c h => ⟨hf _ (sub h), hs c h⟩) (subset_closure hb)
  refine ⟨F, z, e, W, hm, Set.ext fun s => ?_, hx, hw, ?_, ?_, extra⟩
  · rw [failedTests_iff_outside, hx]
    constructor
    · rintro ⟨c, h, hsub⟩
      exact hd _ (sub h) _ hsub
    · intro h
      obtain ⟨c, hm, hsub⟩ := exists_maximal_pattern hc h
      exact ⟨c, subset_closure hm, hsub⟩
  · intro x
    rw [size]
    exact hs b (subset_closure hb)
  · have actual : b ∈ outsidePatterns F {x | x 0 = false} e := by
      rw [hx]
      exact subset_closure hb
    obtain ⟨y, hy, eq⟩ := actual
    refine ⟨y, hy, ?_⟩
    have trace : {i | b i = true} = e ⁻¹' F y := by
      rw [← eq]
      exact Set.ext fun i => code_true_iff _ _ _
    rw [origin, trace, Set.image_preimage_eq_range_inter, hm.2.2.2.2]

/-- A finite anchor gives admissible cross intersections and cannot
create a new obstruction to a positive test at the center. -/
theorem exists_anchored_model {S : Set ℕ} {K : Set (Set ℕ)}
    (hS : S.Infinite) (hp : TracePresentation S K) :
    ∃ (F : Branch → Set ℕ) (z : Branch) (e : ℕ ↪ ℕ) (W : Set ℕ),
      SpectrumModel S F z e ∧ FailedTests F {x | x 0 = false} e = K ∧
      W.Finite ∧ (∀ x, (F x ∩ W).ncard ∈ S) ∧
      (∃ y : Branch, y 0 ≠ false ∧ F z ∩ W ⊆ F y) ∧
      ∀ x, x ≠ z → ∀ D : Finset ℕ, ∃ i ∈ F x, i ∉ D ∧ ∀ y, i ∈ F y → x 0 = y 0 := by
  obtain ⟨F, z, e, W, hm, hk, _, hw, size, ⟨y, hy, eq⟩, extra⟩ :=
    exists_anchored_minimum hS hp
  exact ⟨F, z, e, W, hm, hk, hw, size, ⟨y, hy, eq.le.trans Set.inter_subset_right⟩, extra⟩

end InfiniteFamilies
