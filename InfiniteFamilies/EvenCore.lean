import InfiniteFamilies.Spectrum
import InfiniteFamilies.Coordinates
import Mathlib.Algebra.Ring.Parity

/-!
Parity correction. Core labels at the distinguished point are all the natural
numbers, and other points have finite cores. A stop at n sees [0,2n).
An outside row S gets one marker at each n for which that prefix meets S oddly.
Side-specific copies cancel unwanted parity changes within the two halves.
-/

namespace InfiniteFamilies

private def segment (n : ℕ) : Set ℕ := Set.Iio (2*n)

private theorem segment_finite (n : ℕ) : (segment n).Finite := Set.finite_Iio _

private theorem segment_card (n : ℕ) : (segment n).ncard = 2*n := by
  rw [segment, ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]

private theorem segment_inter (m n : ℕ) : segment m ∩ segment n = segment (min m n) := by
  unfold segment
  rw [Set.Iio_inter_Iio]
  congr 1
  omega

private def flags (S : Set ℕ) : Set ℕ := {n | ¬ Even (segment n ∩ S).ncard}

private theorem flags_finite {S : Set ℕ} (hf : S.Finite) (he : Even S.ncard) :
    (flags S).Finite := by
  obtain ⟨m, hm⟩ := hf.exists_le
  apply (Set.finite_Iic_nat m).subset
  intro n hn
  change n ≤ m
  by_contra! h
  have hs : S ⊆ segment n := fun i hi => by
    change i < 2*n
    have := hm i hi
    omega
  exact hn ((Set.inter_eq_self_of_subset_right hs).symm ▸ he)

private theorem tests_flags {S : Branch → Set ℕ} (hc : ClopenTests S) :
    ClopenTests (fun x => flags (S x)) := by
  intro n
  let f (x : Branch) (i : Fin (2*n)) := code S x i.val
  have hf : Continuous f := continuous_pi fun i =>
    (continuous_apply i.val).comp ((continuous_code_iff S).mpr hc)
  let V : Set Branch := {x | n ∈ flags (S x)}
  have hv : V = f ⁻¹' (f '' V) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
    rintro x ⟨y, hy, eq⟩
    have h : segment n ∩ S y = segment n ∩ S x := by
      ext i
      refine and_congr_right fun hi => ?_
      rw [← code_true_iff, ← code_true_iff]
      exact iff_of_eq (congrArg (· = true) (congrFun eq ⟨i, hi⟩))
    change ¬ Even (segment n ∩ S x).ncard
    rw [← h]
    exact hy
  change IsClopen V
  rw [hv]
  exact (isClopen_discrete _).preimage hf

private def insideRow (a b : Set ℕ) := pack (pack a b) (pack b ∅)
private def outsideRow (s : Set ℕ) :=
  pack (pack s (flags s)) (pack ∅ (pack s (flags s)))
private def origin := insideRow Set.univ ∅
private def stop (n : ℕ) := insideRow (segment n) {n}

private theorem outside_finite {S : Set ℕ} (hf : S.Finite) (he : Even S.ncard) :
    (outsideRow S).Finite := by
  have h := pack_finite hf (flags_finite hf he)
  exact pack_finite h (pack_finite Set.finite_empty h)

private theorem stop_finite (n : ℕ) : (stop n).Finite :=
  pack_finite (pack_finite (segment_finite n) (Set.finite_singleton _))
    (pack_finite (Set.finite_singleton _) Set.finite_empty)

private theorem origin_inside {a : Set ℕ} (ha : a.Finite) (b : Set ℕ) :
    (origin ∩ insideRow a b).ncard = a.ncard := by
  simp only [origin, insideRow, pack_inter, Set.univ_inter, Set.empty_inter]
  rw [pack_card (pack_finite ha Set.finite_empty)
      (pack_finite Set.finite_empty Set.finite_empty),
    pack_card ha Set.finite_empty, pack_card Set.finite_empty Set.finite_empty]
  simp

private theorem origin_outside {s : Set ℕ} (hs : s.Finite) :
    (origin ∩ outsideRow s).ncard = s.ncard := by
  simp only [origin, insideRow, outsideRow, pack_inter, Set.univ_inter, Set.empty_inter]
  rw [pack_card (pack_finite hs Set.finite_empty)
      (pack_finite Set.finite_empty Set.finite_empty),
    pack_card hs Set.finite_empty, pack_card Set.finite_empty Set.finite_empty]
  simp

private theorem stops_even (m n : ℕ) : Even (stop m ∩ stop n).ncard := by
  simp only [stop, insideRow, pack_inter, segment_inter, Set.empty_inter]
  have h := (Set.finite_singleton m).inter_of_left {n}
  have hf := segment_finite (min m n)
  rw [pack_card (pack_finite hf h) (pack_finite h Set.finite_empty), pack_card hf h,
    pack_card h Set.finite_empty, segment_card, Set.ncard_empty, Nat.even_iff]
  omega

private theorem outsides_even {s : Set ℕ} (hs : s.Finite) (he : Even s.ncard)
    (t : Set ℕ) : Even (outsideRow s ∩ outsideRow t).ncard := by
  simp only [outsideRow, pack_inter, Set.empty_inter]
  have h := pack_finite (hs.inter_of_left t) ((flags_finite hs he).inter_of_left (flags t))
  rw [pack_card h (pack_finite Set.finite_empty h), pack_card Set.finite_empty h,
    Set.ncard_empty, zero_add]
  exact ⟨_, rfl⟩

private theorem mixed_even (n : ℕ) (s : Set ℕ) : Even (stop n ∩ outsideRow s).ncard := by
  simp only [stop, insideRow, outsideRow, pack_inter, Set.inter_empty, Set.empty_inter]
  have h := (Set.finite_singleton n).inter_of_left (flags s)
  have hf := (segment_finite n).inter_of_left s
  rw [pack_card (pack_finite hf h) (pack_finite Set.finite_empty Set.finite_empty),
    pack_card hf h, pack_card Set.finite_empty Set.finite_empty, Set.ncard_empty,
    Nat.even_iff]
  by_cases hn : Even (segment n ∩ s).ncard
  · have hem : {n} ∩ flags s = ∅ := by
      ext i
      simp [flags, hn]
    rw [hem, Set.ncard_empty]
    rw [Nat.even_iff] at hn
    omega
  · have heq : {n} ∩ flags s = {n} :=
      Set.inter_eq_self_of_subset_left (Set.singleton_subset_iff.mpr hn)
    rw [heq, Set.ncard_singleton]
    rw [Nat.even_iff] at hn
    omega

private def zeroBranch : Branch := fun _ => false
private def headZero (x : Branch) (n : ℕ) : Prop := ∀ j < n, x j = false
private def run (x : Branch) : Set ℕ := {i | headZero x (i/2 + 1)}
private def mark (x : Branch) : Set ℕ := {n | headZero x n ∧ x n = true}

private theorem headZero_clopen (n : ℕ) : IsClopen {x | headZero x n} := by
  have eq : {x | headZero x n} = levelWord n ⁻¹' {levelWord n zeroBranch} :=
    Set.ext fun _ => levelWord_eq_iff.symm
  rw [eq]
  exact (isClopen_discrete _).preimage (continuous_levelWord _)

private theorem tests_inside : ClopenTests (fun x => insideRow (run x) (mark x)) := by
  have a : ClopenTests run := fun _ => headZero_clopen _
  have b : ClopenTests mark := fun n => (headZero_clopen n).inter
    ((isClopen_discrete {true}).preimage (continuous_apply n))
  have e : ClopenTests (fun _ => ∅) := fun _ => isClopen_empty
  exact tests_pack (tests_pack a b) (tests_pack b e)

private theorem tests_outside {S : Branch → Set ℕ} (hs : ClopenTests S) :
    ClopenTests (fun x => outsideRow (S x)) := by
  have u := tests_pack hs (tests_flags hs)
  have e : ClopenTests (fun _ => ∅) := fun _ => isClopen_empty
  exact tests_pack u (tests_pack e u)

private theorem first_one {x : Branch} {n : ℕ} (h : headZero x n) (hn : x n = true) :
    insideRow (run x) (mark x) = stop n := by
  have r : run x = segment n := by
    ext i
    change headZero x (i/2 + 1) ↔ i < 2*n
    constructor
    · intro hi
      by_contra! he
      have hx := hi n (by omega)
      simp [hn] at hx
    · exact fun hi j hj => h j (by omega)
  have m : mark x = {n} := by
    ext j
    constructor
    · rintro ⟨hz, ho⟩
      exact le_antisymm (le_of_not_gt (fun hlt => by simpa [hn] using hz n hlt))
        (le_of_not_gt (fun hlt => by simpa [ho] using h j hlt))
    · rintro rfl
      exact ⟨h, hn⟩
  rw [r, m]
  rfl

private def rest (x : Branch) : Branch := fun j => x (j+1)

private def core (T : Branch → Set ℕ) (x : Branch) :=
  if x 0 = false then insideRow (run x) (mark x) else outsideRow (T (rest x))

private theorem core_tests {T : Branch → Set ℕ} (hc : ClopenTests T) : ClopenTests (core T) := by
  have hh : IsClopen {x : Branch | x 0 = false} :=
    (isClopen_discrete {false}).preimage (continuous_apply 0)
  have hs : ClopenTests (fun x => T (rest x)) :=
    fun i => (hc i).preimage (continuous_pi fun j => continuous_apply (j+1))
  intro i
  have eq : {x | i ∈ core T x} =
      ({x : Branch | x 0 = false} ∩ {x | i ∈ insideRow (run x) (mark x)}) ∪
      ({x : Branch | x 0 = false}ᶜ ∩ {x | i ∈ outsideRow (T (rest x))}) := by
    ext x
    by_cases h : x 0 = false <;> simp [core, h]
  rw [eq]
  exact (hh.inter (tests_inside i)).union (hh.compl.inter (tests_outside hs i))

private theorem core_zero (T : Branch → Set ℕ) : core T zeroBranch = origin := by
  have r : run zeroBranch = Set.univ :=
    Set.eq_univ_of_forall fun _ _ _ => rfl
  have m : mark zeroBranch = ∅ := by ext n; simp [mark, zeroBranch]
  rw [core, ite_eq_left (show zeroBranch 0 = false from rfl), r, m]
  rfl

private theorem core_nonzero (T : Branch → Set ℕ) {x : Branch} (hx : x ≠ zeroBranch) :
    (∃ n, core T x = stop n) ∨ ∃ b, core T x = outsideRow (T b) := by
  unfold core
  split
  · obtain ⟨n, h, hn⟩ := first_diff_of_ne hx
    exact Or.inl ⟨n, first_one h (Bool.eq_true_of_not_eq_false hn)⟩
  · exact Or.inr ⟨_, rfl⟩

private theorem orig_tag : origin = Set.range (firstTag.trans firstTag) := by
  simp [origin, insideRow, pack]
  exact (Set.range_comp firstTag firstTag).symm

private theorem core_pairs {T : Branch → Set ℕ}
    (hf : ∀ b, (T b).Finite) (he : ∀ b, Even (T b).ncard) (x y : Branch) (hne : x ≠ y) :
    (core T x ∩ core T y).Finite ∧ Even (core T x ∩ core T y).ncard := by
  have fin (u : Branch) (hu : u ≠ zeroBranch) : (core T u).Finite := by
    rcases core_nonzero T hu with ⟨n, hn⟩ | ⟨b, hb⟩
    · rw [hn]; exact stop_finite _
    · rw [hb]; exact outside_finite (hf _) (he _)
  have cen (u : Branch) (hu : u ≠ zeroBranch) : Even (origin ∩ core T u).ncard := by
    rcases core_nonzero T hu with ⟨n, hn⟩ | ⟨b, hb⟩
    · rw [hn, stop, origin_inside (segment_finite _), segment_card]
      exact even_two_mul _
    · rw [hb, origin_outside (hf _)]
      exact he _
  by_cases hx : x = zeroBranch
  · subst x
    rw [core_zero]
    exact ⟨(fin y hne.symm).inter_of_right _, cen y hne.symm⟩
  refine ⟨(fin x hx).inter_of_left _, ?_⟩
  by_cases hy : y = zeroBranch
  · rw [hy, core_zero, Set.inter_comm]
    exact cen x hx
  rcases core_nonzero T hx with ⟨m, hm⟩ | ⟨a, ha⟩ <;>
    rcases core_nonzero T hy with ⟨n, hn⟩ | ⟨b, hb⟩
  · rw [hm, hn]; exact stops_even _ _
  · rw [hm, hb]; exact mixed_even _ _
  · rw [ha, hn, Set.inter_comm]; exact mixed_even _ _
  · rw [ha, hb]; exact outsides_even (hf _) (he _) _

/-- Parity correction preserves the complete trace of every outside point on
the distinguished member. The intersections with the latter already realize
all even sizes. Noncentral rows will receive infinite private tails later. -/
theorem exists_even_core (T : Branch → Set ℕ) (hc : ∀ i, IsClopen {x | i ∈ T x})
    (hf : ∀ b, (T b).Finite) (he : ∀ b, Even (T b).ncard) (h0 : ∅ ∈ Set.range T) :
    ∃ (C : Branch → Set ℕ) (a : ℕ ↪ ℕ) (z : Branch),
      z 0 = false ∧ (∀ i, IsClopen {x | i ∈ C x}) ∧ C z = Set.range a ∧
      (∀ y : Branch, y 0 ≠ false → ∀ i, a i ∈ C y ↔ i ∈ T (fun j => y (j+1))) ∧
      (∀ x y, x ≠ y → (C x ∩ C y).Finite ∧ Even (C x ∩ C y).ncard) ∧
      ∀ n : ℕ, ∃ y, z ≠ y ∧ (C z ∩ C y).ncard = 2*n := by
  refine ⟨core T, firstTag.trans firstTag, zeroBranch, rfl, core_tests hc,
    (core_zero T).trans orig_tag, ?_, core_pairs hf he, ?_⟩
  · intro y hy i
    rw [core, ite_eq_right hy]
    exact (mem_first _ _ _).trans (mem_first _ _ _)
  · intro n
    rw [core_zero]
    by_cases hn : n = 0
    · obtain ⟨b, hb⟩ := h0
      let y : Branch := fun j => Nat.casesOn j true b
      have hy : y 0 ≠ false := by change true ≠ false; decide
      refine ⟨y, fun h => hy (congrFun h.symm 0), ?_⟩
      rw [core, ite_eq_right hy, show rest y = b from rfl, origin_outside (hf _), hb, hn]
      simp
    · let y : Branch := fun j => decide (j = n)
      have h : headZero y n := fun j hj => by simp [y, hj.ne]
      have hy : y n = true := by simp [y]
      refine ⟨y, fun e => by simpa [zeroBranch, hy] using congrFun e n, ?_⟩
      rw [core, ite_eq_left (h 0 (Nat.pos_of_ne_zero hn)), first_one h hy, stop,
        origin_inside (segment_finite _), segment_card]

end InfiniteFamilies
