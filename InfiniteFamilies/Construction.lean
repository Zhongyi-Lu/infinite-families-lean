import InfiniteFamilies.Coordinates
import InfiniteFamilies.Spectrum

/-!
A family with a distinguished branch. Its even labels can be imitated on the
opposite half of Cantor space according to an arbitrary continuous trace T.
Every other branch also has infinitely many odd labels from its own half.
-/

namespace InfiniteFamilies

open Topology

private def center : Branch := fun _ => false
private def leftSide : Set Branch := {x | x 0 = false}

private theorem left_clopen : IsClopen leftSide :=
  (isClopen_discrete {false}).preimage (continuous_apply 0)

private def tailBits (x : Branch) : Branch := fun n => x (n + 1)

private theorem tail_surj (b : Branch) : ∃ x ∉ leftSide, tailBits x = b :=
  ⟨fun n => Nat.casesOn n true b, by change true ≠ false; decide, rfl⟩

private def prefixLabels (x : Branch) : Set ℕ :=
  {i | x ∈ cylinder (node center (i+1))}

private theorem prefix_finite {x : Branch} (hx : x ≠ center) : (prefixLabels x).Finite := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  apply (Set.finite_Iic_nat j).subset
  intro i hi
  change i ≤ j
  by_contra! hji
  have eq := mem_cylinder_iff.mp hi
  rw [length_node] at eq
  exact hj (congrFun (List.ofFn_injective eq) ⟨j, Nat.lt_succ_of_lt hji⟩)

private theorem prefix_full : prefixLabels center = Set.univ := by
  exact Set.eq_univ_of_forall fun i => mem_cylinder_iff.mpr (by rw [length_node])

variable (T : Branch → Set ℕ)

private def shared (x : Branch) : Set ℕ :=
  if x 0 = false then prefixLabels x else T (tailBits x)

private def graft (x : Branch) : Set ℕ :=
  pack (shared T x) (offPath center x)

private theorem center_eq : graft T center = Set.range firstTag := by
  simp [graft, pack, shared, show center 0 = false from rfl, prefix_full, offPath]

private theorem graft_continuous (hc : ∀ i, IsClopen {b | i ∈ T b}) :
    Continuous (code (graft T)) := by
  have hs : ClopenTests (shared T) := by
    intro j
    have h : {x | j ∈ shared T x} =
        (leftSide ∩ cylinder (node center (j+1))) ∪ (leftSideᶜ ∩ tailBits ⁻¹' {b | j ∈ T b}) := by
      ext x
      by_cases hx : x 0 = false <;> simp [shared, hx, leftSide, prefixLabels]
    rw [h]
    exact (left_clopen.inter (isClopen_cylinder _)).union
      (left_clopen.compl.inter ((hc j).preimage (continuous_pi fun _ => continuous_apply _)))
  exact (continuous_code_iff _).mpr (tests_pack hs (offPath_clopen center))

private theorem graft_family (hf : ∀ b, (T b).Finite) : IsFamily Set.univ (graft T) := by
  refine ⟨fun _ => Set.subset_univ _, ?_, ?_⟩
  · intro x
    by_cases hx : x = center
    · rw [hx, center_eq]
      exact Set.infinite_range_of_injective firstTag.injective
    · exact ((offPath_infinite hx).image secondTag.injective.injOn).mono Set.subset_union_right
  · intro x y hne
    have finite {z : Branch} (hz : z ≠ center) : (shared T z).Finite := by
      unfold shared
      split
      · exact prefix_finite hz
      · exact hf _
    have hev : (shared T x ∩ shared T y).Finite := by
      by_cases hx : x = center
      · exact (finite (show y ≠ center from hx ▸ hne.symm)).inter_of_right _
      · exact (finite hx).inter_of_left _
    unfold graft
    rw [pack_inter]
    exact pack_finite hev ((path_finite_inter treeIndex hne).subset fun _ h =>
      ⟨h.1.1, h.2.1⟩)

private theorem graft_cover (hc : ∀ i, IsClopen {b | i ∈ T b}) (D : Finset ℕ) (k : ℕ) :
    PositiveCover (graft T) leftSide D k ↔ ∃ t : Finset ℕ, t.card ≤ k ∧
      (∀ i ∈ t, firstTag i ∉ D) ∧ ∀ b, ¬ (t : Set ℕ) ⊆ T b := by
  refine positiveCover_of_center T (graft T) firstTag center rfl (graft_continuous T hc)
    (center_eq T) ?_ ?_ D k
  · intro y hy i
    rw [graft, mem_first, shared, ite_eq_right hy]
    rfl
  · intro x hx D'
    obtain ⟨_, ⟨i, hi, rfl⟩, hd⟩ :=
      ((offPath_infinite hx).image secondTag.injective.injOn).exists_notMem_finset D'
    exact ⟨secondTag i, (mem_second _ _ _).mpr hi, hd,
      fun _ hy => offPath_side hi ((mem_second _ _ _).mp hy)⟩

private theorem graft_spectrum (hf : ∀ b, (T b).Finite) (he : ∅ ∈ Set.range T) :
    spectrum (graft T) = Set.univ := by
  have shared_inter (y : Branch) :
      graft T center ∩ graft T y = firstTag '' shared T y := by
    rw [center_eq]
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨i, rfl⟩, hi⟩
      exact ⟨i, (mem_first _ _ _).mp hi, rfl⟩
    · rintro _ ⟨i, hi, rfl⟩
      exact ⟨Set.mem_range_self i, (mem_first _ _ _).mpr hi⟩
  apply Set.eq_univ_of_forall
  intro n
  suffices h : ∃ y, center ≠ y ∧ shared T y = (↑(Finset.range n) : Set ℕ) by
    obtain ⟨y, hne, hy⟩ := h
    refine ⟨center, y, hne, (graft_family T hf).finiteInter _ _ hne, ?_⟩
    rw [shared_inter, hy, Set.ncard_image_of_injective _ firstTag.injective,
      Set.ncard_coe_finset, Finset.card_range]
  by_cases hn : n = 0
  · obtain ⟨b, hb⟩ := he
    obtain ⟨y, hy, rfl⟩ := tail_surj b
    exact ⟨y, fun h => hy (h ▸ (show center ∈ leftSide from rfl)),
      by rw [shared, ite_eq_right (show ¬y 0 = false from hy), hb, hn]; simp⟩
  · let y : Branch := fun j => decide (j = n)
    have hy : y 0 = false := by simp [y, Ne.symm hn]
    have diff : center n ≠ y n := by simp [y, center]
    refine ⟨y, fun h => diff (congrFun h n), ?_⟩
    rw [shared, ite_eq_left hy]
    ext i
    change y ∈ cylinder (node center (i+1)) ↔ i ∈ Finset.range n
    rw [mem_cylinder_iff, length_node, Finset.mem_range]
    constructor
    · intro h
      exact lt_of_not_ge fun hi =>
        diff (congrFun (List.ofFn_injective h) ⟨n, Nat.lt_succ_of_le hi⟩).symm
    · intro hi
      unfold node
      apply congrArg List.ofFn
      funext j
      have hj : j.val < n := lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) hi
      simp [y, center, hj.ne]

/-- Realize a continuous family of finite traces on one distinguished member.
For *every* forbidden set, a shortest positive certificate at that point
already determines the optimal width for the entire target clopen. -/
theorem exists_trace_model (hc : ∀ i, IsClopen {b | i ∈ T b}) (hf : ∀ b, (T b).Finite)
    (he : ∅ ∈ Set.range T) :
    ∃ (F : Branch → Set ℕ) (U : Set Branch) (x : Branch) (e : ℕ ↪ ℕ),
      IsFamily Set.univ F ∧ IsClosedEmbedding (code F) ∧
      IsClopen U ∧ x ∈ U ∧ U ≠ Set.univ ∧ F x = Set.range e ∧
      U = {b | b 0 = false} ∧ spectrum F = Set.univ ∧
      (∀ s : Set ℕ, (∃ y ∉ U, e ⁻¹' F y = s) ↔ s ∈ Set.range T) ∧
      ∀ D k, PositiveCover F U D k ↔ ∃ t : Finset ℕ, t.card ≤ k ∧
        (∀ i ∈ t, e i ∉ D) ∧ ∀ b, ¬ (t : Set ℕ) ⊆ T b := by
  have fam := graft_family T hf
  refine ⟨graft T, leftSide, center, firstTag, fam,
    fam.closedEmbedding_iff.mpr ((continuous_code_iff _).mp (graft_continuous T hc)),
    left_clopen, rfl, ?_, center_eq T, rfl, graft_spectrum T hf he, ?_, graft_cover T hc⟩
  · obtain ⟨y, hy, _⟩ := tail_surj center
    exact fun he => hy (he.symm ▸ Set.mem_univ y)
  · have pre (y : Branch) (hy : y ∉ leftSide) :
        firstTag ⁻¹' graft T y = T (tailBits y) := by
      ext i
      rw [Set.mem_preimage, graft, mem_first, shared, ite_eq_right (show ¬y 0 = false from hy)]
    intro s
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨tailBits y, (pre y hy).symm⟩
    · rintro ⟨b, rfl⟩
      obtain ⟨y, hy, rfl⟩ := tail_surj b
      exact ⟨y, hy, pre y hy⟩

end InfiniteFamilies
