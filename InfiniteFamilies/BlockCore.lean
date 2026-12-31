import InfiniteFamilies.Copies
import InfiniteFamilies.Spectrum
import Mathlib.Data.Nat.Pairing

/-!
Correct intersections modulo an arbitrary positive block length. A left stop
at n owns all d markers at that level. An outside trace takes exactly enough
of them to round its overlap with the first d*n labels up to a multiple of d.
Copies used only on the outside make its internal overlaps divisible as well.
-/

namespace InfiniteFamilies

/-- Least nonnegative correction to a multiple of d. -/
def blockGap (d c : ℕ) : ℕ := (d - c % d) % d

theorem dvd_add_blockGap {d : ℕ} (hd : 0 < d) (c : ℕ) : d ∣ c + blockGap d c := by
  apply Nat.dvd_of_mod_eq_zero
  unfold blockGap
  rw [Nat.add_mod_mod, ← Nat.mod_add_mod c d, Nat.add_sub_of_le (Nat.mod_lt c hd).le,
    Nat.mod_self]

private def segment (d n : ℕ) : Set ℕ := Set.Iio (d*n)

private theorem segment_finite (d n : ℕ) : (segment d n).Finite := Set.finite_Iio _

private theorem segment_card (d n : ℕ) : (segment d n).ncard = d*n := by
  rw [segment, ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]

private theorem segment_inter (d m n : ℕ) :
    segment d m ∩ segment d n = segment d (min m n) := by
  unfold segment
  rw [Set.Iio_inter_Iio]
  rcases le_total m n with h | h
  · rw [min_eq_left h, min_eq_left (Nat.mul_le_mul_left d h)]
  · rw [min_eq_right h, min_eq_right (Nat.mul_le_mul_left d h)]

private def stripe (n h : ℕ) : Set ℕ :=
  {i | (Nat.unpair i).1 = n ∧ (Nat.unpair i).2 < h}

private theorem stripe_image (n h : ℕ) : stripe n h = Nat.pair n '' Set.Iio h := by
  apply Set.Subset.antisymm
  · rintro i ⟨he, hi⟩
    exact ⟨_, hi, he ▸ Nat.pair_unpair i⟩
  · rintro _ ⟨j, hj, rfl⟩
    simp only [stripe, Set.mem_ofPred_eq, Nat.unpair_pair, true_and]
    exact hj

private theorem stripe_finite (n h : ℕ) : (stripe n h).Finite := by
  rw [stripe_image]
  exact (Set.finite_Iio h).image _

private theorem stripe_card (n h : ℕ) : (stripe n h).ncard = h := by
  have inj : Function.Injective (Nat.pair n) := fun _ _ e => (Nat.pair_eq_pair.mp e).2
  rw [stripe_image, Set.ncard_image_of_injective _ inj, ← Finset.coe_range,
    Set.ncard_coe_finset, Finset.card_range]

private def flags (d : ℕ) (S : Set ℕ) : Set ℕ :=
  {i | (Nat.unpair i).2 < blockGap d (segment d (Nat.unpair i).1 ∩ S).ncard}

variable {d : ℕ}

private theorem stripe_flags (hd : 0 < d) (n : ℕ) (s : Set ℕ) :
    stripe n d ∩ flags d s = stripe n (blockGap d (segment d n ∩ s).ncard) := by
  ext i
  constructor
  · rintro ⟨⟨h, _⟩, hi⟩
    exact ⟨h, h ▸ (show (Nat.unpair i).2 <
      blockGap d (segment d (Nat.unpair i).1 ∩ s).ncard from hi)⟩
  · rintro ⟨h, hi⟩
    exact ⟨⟨h, hi.trans (Nat.mod_lt _ hd)⟩, show (Nat.unpair i).2 <
      blockGap d (segment d (Nat.unpair i).1 ∩ s).ncard by rwa [h]⟩

private theorem flags_finite (hd : 0 < d) {S : Set ℕ} (hf : S.Finite) (he : d ∣ S.ncard) :
    (flags d S).Finite := by
  obtain ⟨m, hm⟩ := hf.exists_le
  apply (((Set.finite_Iic_nat m).prod (Set.finite_Iio d)).image
    (fun p : ℕ × ℕ => Nat.pair p.1 p.2)).subset
  intro i hi
  change (Nat.unpair i).2 < blockGap d (segment d (Nat.unpair i).1 ∩ S).ncard at hi
  refine ⟨Nat.unpair i, ⟨?_, hi.trans (Nat.mod_lt _ hd)⟩, Nat.pair_unpair i⟩
  change (Nat.unpair i).1 ≤ m
  by_contra! h
  have hs : S ⊆ segment d (Nat.unpair i).1 := fun j hj =>
    lt_of_lt_of_le (lt_of_le_of_lt (hm j hj) h) (Nat.le_mul_of_pos_left _ hd)
  rw [Set.inter_eq_self_of_subset_right hs, blockGap, Nat.mod_eq_zero_of_dvd he,
    Nat.sub_zero, Nat.mod_self] at hi
  exact Nat.not_lt_zero _ hi

private theorem tests_flags (d : ℕ) {S : Branch → Set ℕ} (hc : ClopenTests S) :
    ClopenTests (fun x => flags d (S x)) := by
  intro k
  let n := (Nat.unpair k).1
  let f (x : Branch) (i : Fin (d*n)) := code S x i.val
  have hf : Continuous f := continuous_pi fun i =>
    (continuous_apply i.val).comp ((continuous_code_iff S).mpr hc)
  let V : Set Branch := {x | k ∈ flags d (S x)}
  have hv : V = f ⁻¹' (f '' V) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
    rintro x ⟨y, hy, eq⟩
    have h : segment d n ∩ S y = segment d n ∩ S x := by
      ext i
      refine and_congr_right fun hi => ?_
      rw [← code_true_iff, ← code_true_iff]
      exact iff_of_eq (congrArg (· = true) (congrFun eq ⟨i, hi⟩))
    change (Nat.unpair k).2 < blockGap d (segment d n ∩ S x).ncard
    rw [← h]
    exact hy
  change IsClopen V
  rw [hv]
  exact (isClopen_discrete _).preimage hf

private def insideRow (a b : Set ℕ) := pack (pack a b) ∅
private def outsideRow (d : ℕ) (s : Set ℕ) :=
  pack (pack s (flags d s)) (copies (d-1) (pack s (flags d s)))
private def origin := insideRow Set.univ ∅
private def stop (d n : ℕ) := insideRow (segment d n) (stripe n d)

private theorem outside_finite (hd : 0 < d) {S : Set ℕ} (hf : S.Finite) (he : d ∣ S.ncard) :
    (outsideRow d S).Finite := by
  have h := pack_finite hf (flags_finite hd hf he)
  exact pack_finite h (copies_finite _ h)

private theorem stop_finite (d n : ℕ) : (stop d n).Finite :=
  pack_finite (pack_finite (segment_finite d n) (stripe_finite _ _)) Set.finite_empty

private theorem origin_inside {a : Set ℕ} (ha : a.Finite) (b : Set ℕ) :
    (origin ∩ insideRow a b).ncard = a.ncard := by
  simp only [origin, insideRow, pack_inter, Set.univ_inter, Set.empty_inter]
  rw [pack_card (pack_finite ha Set.finite_empty) Set.finite_empty, pack_card ha Set.finite_empty]
  simp

private theorem origin_outside (d : ℕ) {s : Set ℕ} (hs : s.Finite) :
    (origin ∩ outsideRow d s).ncard = s.ncard := by
  simp only [origin, insideRow, outsideRow, pack_inter, Set.univ_inter, Set.empty_inter]
  rw [pack_card (pack_finite hs Set.finite_empty) Set.finite_empty, pack_card hs Set.finite_empty]
  simp

private theorem stops_dvd (d m n : ℕ) : d ∣ (stop d m ∩ stop d n).ncard := by
  simp only [stop, insideRow, pack_inter, segment_inter, Set.empty_inter]
  have h := (stripe_finite m d).inter_of_left (stripe n d)
  have hf := segment_finite d (min m n)
  rw [pack_card (pack_finite hf h) Set.finite_empty, pack_card hf h, segment_card,
    Set.ncard_empty, Nat.add_zero]
  apply Nat.dvd_add (dvd_mul_right _ _)
  by_cases hm : m = n
  · rw [hm, Set.inter_self, stripe_card]
  have hdis : stripe m d ∩ stripe n d = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    fun _ hi => hm (hi.1.1.symm.trans hi.2.1)
  rw [hdis, Set.ncard_empty]
  exact dvd_zero _

private theorem outsides_dvd (hd : 0 < d) {s : Set ℕ} (hs : s.Finite) (he : d ∣ s.ncard)
    (t : Set ℕ) : d ∣ (outsideRow d s ∩ outsideRow d t).ncard := by
  unfold outsideRow
  rw [pack_inter, copies_inter]
  have h := (pack_finite hs (flags_finite hd hs he)).inter_of_left (pack t (flags d t))
  rw [pack_card h (copies_finite _ h), copies_card _ h, Nat.add_comm, ← Nat.succ_mul,
    Nat.succ_eq_add_one, Nat.sub_add_cancel hd]
  exact dvd_mul_right _ _

private theorem mixed_dvd (hd : 0 < d) (n : ℕ) (s : Set ℕ) :
    d ∣ (stop d n ∩ outsideRow d s).ncard := by
  simp only [stop, insideRow, outsideRow, pack_inter, Set.empty_inter, stripe_flags hd]
  have hf := (segment_finite d n).inter_of_left s
  have h := stripe_finite n (blockGap d (segment d n ∩ s).ncard)
  rw [pack_card (pack_finite hf h) Set.finite_empty, pack_card hf h, stripe_card,
    Set.ncard_empty, Nat.add_zero]
  exact dvd_add_blockGap hd _

private def zeroBranch : Branch := fun _ => false
private def headZero (x : Branch) (n : ℕ) : Prop := ∀ j < n, x j = false
private def run (d : ℕ) (x : Branch) : Set ℕ := {i | headZero x (i/d + 1)}
private def mark (d : ℕ) (x : Branch) : Set ℕ :=
  {i | headZero x (Nat.unpair i).1 ∧ x (Nat.unpair i).1 = true ∧ (Nat.unpair i).2 < d}

private theorem headZero_clopen (n : ℕ) : IsClopen {x | headZero x n} := by
  have eq : {x | headZero x n} = levelWord n ⁻¹' {levelWord n zeroBranch} :=
    Set.ext fun _ => levelWord_eq_iff.symm
  rw [eq]
  exact (isClopen_discrete _).preimage (continuous_levelWord _)

private theorem tests_inside (d : ℕ) :
    ClopenTests (fun x => insideRow (run d x) (mark d x)) := by
  have a : ClopenTests (run d) := fun _ => headZero_clopen _
  have b : ClopenTests (mark d) := by
    intro i
    by_cases hi : (Nat.unpair i).2 < d
    · simp only [mark, Set.mem_ofPred_eq, hi, and_true]
      exact (headZero_clopen _).inter
        ((isClopen_discrete {true}).preimage (continuous_apply _))
    · simpa [mark, hi] using (isClopen_empty : IsClopen (∅ : Set Branch))
  have e : ClopenTests (fun _ => ∅) := fun _ => isClopen_empty
  exact tests_pack (tests_pack a b) e

private theorem tests_outside (d : ℕ) {S : Branch → Set ℕ} (hs : ClopenTests S) :
    ClopenTests (fun x => outsideRow d (S x)) := by
  have u := tests_pack hs (tests_flags d hs)
  exact tests_pack u (tests_copies _ u)

private theorem first_one (hd : 0 < d) {x : Branch} {n : ℕ}
    (h : headZero x n) (hn : x n = true) :
    insideRow (run d x) (mark d x) = stop d n := by
  have r : run d x = segment d n := by
    ext i
    change headZero x (i/d + 1) ↔ i < d*n
    rw [Nat.mul_comm d n, ← Nat.div_lt_iff_lt_mul hd]
    constructor
    · intro hi
      by_contra! he
      have hx := hi n (by omega)
      simp [hn] at hx
    · exact fun hi j hj => h j (by omega)
  have m : mark d x = stripe n d := by
    ext i
    constructor
    · rintro ⟨hz, ho, hj⟩
      exact ⟨le_antisymm (le_of_not_gt (fun hlt => by simpa [hn] using hz n hlt))
        (le_of_not_gt (fun hlt => by simpa [ho] using h _ hlt)), hj⟩
    · rintro ⟨he, hj⟩
      exact ⟨he.symm ▸ h, he.symm ▸ hn, hj⟩
  rw [r, m]
  rfl

private def rest (x : Branch) : Branch := fun j => x (j+1)

private def core (d : ℕ) (T : Branch → Set ℕ) (x : Branch) :=
  if x 0 = false then insideRow (run d (rest x)) (mark d (rest x)) else outsideRow d (T (rest x))

private theorem core_tests (d : ℕ) {T : Branch → Set ℕ} (hc : ClopenTests T) : ClopenTests (core d T) := by
  have hh : IsClopen {x : Branch | x 0 = false} :=
    (isClopen_discrete {false}).preimage (continuous_apply 0)
  have hs : ClopenTests (fun x => T (rest x)) :=
    fun i => (hc i).preimage (continuous_pi fun j => continuous_apply (j+1))
  intro i
  have eq : {x | i ∈ core d T x} =
      ({x : Branch | x 0 = false} ∩ {x | i ∈ insideRow (run d (rest x)) (mark d (rest x))}) ∪
      ({x : Branch | x 0 = false}ᶜ ∩ {x | i ∈ outsideRow d (T (rest x))}) := by
    ext x
    by_cases h : x 0 = false <;> simp [core, h]
  rw [eq]
  have hrest : Continuous rest := continuous_pi fun j => continuous_apply (j+1)
  exact (hh.inter ((tests_inside d i).preimage hrest)).union
    (hh.compl.inter (tests_outside d hs i))

private theorem core_zero (d : ℕ) (T : Branch → Set ℕ) : core d T zeroBranch = origin := by
  have r : run d zeroBranch = Set.univ :=
    Set.eq_univ_of_forall fun _ _ _ => rfl
  have m : mark d zeroBranch = ∅ := by ext n; simp [mark, zeroBranch]
  rw [core, ite_eq_left (show zeroBranch 0 = false from rfl), show rest zeroBranch = zeroBranch from rfl, r, m]
  rfl

private theorem core_nonzero (hd : 0 < d) (T : Branch → Set ℕ) {x : Branch} (hx : x ≠ zeroBranch) :
    (∃ n, core d T x = stop d n) ∨ ∃ b, core d T x = outsideRow d (T b) := by
  unfold core
  split
  · rename_i h0
    have hne : rest x ≠ zeroBranch := by
      intro he
      apply hx
      funext j
      cases j with
      | zero => exact h0
      | succ i => exact congrFun he i
    obtain ⟨n, h, hn⟩ := first_diff_of_ne hne
    exact Or.inl ⟨n, first_one hd h (Bool.eq_true_of_not_eq_false hn)⟩
  · exact Or.inr ⟨_, rfl⟩

private theorem orig_tag : origin = Set.range (firstTag.trans firstTag) := by
  simp [origin, insideRow, pack]
  exact (Set.range_comp firstTag firstTag).symm

private theorem core_pairs (hd : 0 < d) {T : Branch → Set ℕ}
    (hf : ∀ b, (T b).Finite) (he : ∀ b, d ∣ (T b).ncard) (x y : Branch) (hne : x ≠ y) :
    (core d T x ∩ core d T y).Finite ∧ d ∣ (core d T x ∩ core d T y).ncard := by
  have fin (u : Branch) (hu : u ≠ zeroBranch) : (core d T u).Finite := by
    rcases core_nonzero hd T hu with ⟨n, hn⟩ | ⟨b, hb⟩
    · rw [hn]; exact stop_finite _ _
    · rw [hb]; exact outside_finite hd (hf _) (he _)
  have cen (u : Branch) (hu : u ≠ zeroBranch) : d ∣ (origin ∩ core d T u).ncard := by
    rcases core_nonzero hd T hu with ⟨n, hn⟩ | ⟨b, hb⟩
    · rw [hn, stop, origin_inside (segment_finite _ _), segment_card]
      exact dvd_mul_right _ _
    · rw [hb, origin_outside d (hf _)]
      exact he _
  by_cases hx : x = zeroBranch
  · subst x
    rw [core_zero]
    exact ⟨(fin y hne.symm).inter_of_right _, cen y hne.symm⟩
  refine ⟨(fin x hx).inter_of_left _, ?_⟩
  by_cases hy : y = zeroBranch
  · rw [hy, core_zero, Set.inter_comm]
    exact cen x hx
  rcases core_nonzero hd T hx with ⟨m, hm⟩ | ⟨a, ha⟩ <;>
    rcases core_nonzero hd T hy with ⟨n, hn⟩ | ⟨b, hb⟩
  · rw [hm, hn]; exact stops_dvd _ _ _
  · rw [hm, hb]; exact mixed_dvd hd _ _
  · rw [ha, hn, Set.inter_comm]; exact mixed_dvd hd _ _
  · rw [ha, hb]; exact outsides_dvd hd (hf _) (he _) _

/-- Block correction preserves the complete trace of every outside point on
the distinguished member. The intersections with the latter already realize
every multiple of d. Noncentral rows will receive infinite private tails later. -/
theorem exists_block_core {d : ℕ} (hd : 0 < d) (T : Branch → Set ℕ) (hc : ∀ i, IsClopen {x | i ∈ T x})
    (hf : ∀ b, (T b).Finite) (he : ∀ b, d ∣ (T b).ncard) :
    ∃ (C : Branch → Set ℕ) (a : ℕ ↪ ℕ) (z : Branch),
      z 0 = false ∧ (∀ i, IsClopen {x | i ∈ C x}) ∧ C z = Set.range a ∧
      (∀ y : Branch, y 0 ≠ false → ∀ i, a i ∈ C y ↔ i ∈ T (fun j => y (j+1))) ∧
      (∀ x y, x ≠ y → (C x ∩ C y).Finite ∧ d ∣ (C x ∩ C y).ncard) ∧
      ∀ n : ℕ, ∃ y, z ≠ y ∧ (C z ∩ C y).ncard = d*n := by
  refine ⟨core d T, firstTag.trans firstTag, zeroBranch, rfl, core_tests d hc,
    (core_zero d T).trans orig_tag, ?_, core_pairs hd hf he, ?_⟩
  · intro y hy i
    rw [core, ite_eq_right hy]
    exact (mem_first _ _ _).trans (mem_first _ _ _)
  · intro n
    rw [core_zero]
    -- Inside points supply every size, including zero, with no constraint on range T.
    let b : Branch := fun j => decide (j = n)
    let y : Branch := fun j => Nat.casesOn j false b
    have h : headZero b n := fun j hj => by simp [b, hj.ne]
    have hy : b n = true := by simp [b]
    refine ⟨y, fun e => Bool.false_ne_true ((show false = b n from congrFun e (n+1)).trans hy), ?_⟩
    rw [core, ite_eq_left (show y 0 = false from rfl), show rest y = b from rfl,
      first_one hd h hy, stop, origin_inside (segment_finite _ _), segment_card]

end InfiniteFamilies
