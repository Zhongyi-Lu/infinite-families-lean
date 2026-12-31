import InfiniteFamilies.Coordinates
import InfiniteFamilies.Spectrum
import Mathlib.Data.Nat.Pairing

/-!
For the increasing enumeration s of an infinite set, the nth stop owns the
first s n central labels and a private row of s n markers. A trace t takes
just enough markers in each row to round the overlap up to an allowed size.
Only finitely many rows contribute, since the full size of t is allowed.
Pairs leaving the central branch at the same bit can be corrected later.
-/

namespace InfiniteFamilies

variable {s : ℕ → ℕ}

private def roundUp (hs : StrictMono s) (c : ℕ) : ℕ :=
  s (Nat.find (show ∃ n, c ≤ s n from ⟨c, hs.id_le c⟩))

private theorem roundUp_ge (hs : StrictMono s) (c : ℕ) : c ≤ roundUp hs c :=
  Nat.find_spec (show ∃ n, c ≤ s n from ⟨c, hs.id_le c⟩)

private theorem roundUp_le (hs : StrictMono s) {c n : ℕ} (h : c ≤ s n) :
    roundUp hs c ≤ s n :=
  hs.monotone (Nat.find_min' (show ∃ n, c ≤ s n from ⟨c, hs.id_le c⟩) h)

private def gap (hs : StrictMono s) (c : ℕ) : ℕ := roundUp hs c - c

private theorem iio_card (n : ℕ) : (Set.Iio n).ncard = n := by
  rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]

private theorem gap_bound (hs : StrictMono s) (n : ℕ) (t : Set ℕ) :
    gap hs (Set.Iio (s n) ∩ t).ncard ≤ s n := by
  apply (Nat.sub_le _ _).trans
  apply roundUp_le hs
  exact (Set.ncard_le_ncard Set.inter_subset_left (Set.finite_Iio (s n))).trans
    (iio_card _).le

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

private def flags (hs : StrictMono s) (t : Set ℕ) : Set ℕ :=
  {i | (Nat.unpair i).2 < gap hs (Set.Iio (s (Nat.unpair i).1) ∩ t).ncard}

private theorem stripe_flags (hs : StrictMono s) (n : ℕ) (t : Set ℕ) :
    stripe n (s n) ∩ flags hs t = stripe n (gap hs (Set.Iio (s n) ∩ t).ncard) := by
  ext i
  constructor
  · rintro ⟨⟨h, _⟩, hi⟩
    exact ⟨h, h ▸ (show (Nat.unpair i).2 <
      gap hs (Set.Iio (s (Nat.unpair i).1) ∩ t).ncard from hi)⟩
  · rintro ⟨h, hi⟩
    exact ⟨⟨h, hi.trans_le (gap_bound hs n t)⟩, show (Nat.unpair i).2 <
      gap hs (Set.Iio (s (Nat.unpair i).1) ∩ t).ncard by rwa [h]⟩

private theorem flags_finite (hs : StrictMono s) {t : Set ℕ} (hf : t.Finite)
    (he : t.ncard ∈ Set.range s) : (flags hs t).Finite := by
  obtain ⟨m, hm⟩ := hf.exists_le
  obtain ⟨k, hk⟩ := he
  apply (((Set.finite_Iic_nat m).prod (Set.finite_Iio (s m))).image
    (fun p : ℕ × ℕ => Nat.pair p.1 p.2)).subset
  intro i hi
  change (Nat.unpair i).2 < gap hs (Set.Iio (s (Nat.unpair i).1) ∩ t).ncard at hi
  have hn : (Nat.unpair i).1 ≤ m := by
    by_contra! h
    have ht : t ⊆ Set.Iio (s (Nat.unpair i).1) := fun j hj =>
      ((hm j hj).trans_lt h).trans_le (hs.id_le _)
    rw [Set.inter_eq_self_of_subset_right ht, gap,
      Nat.sub_eq_zero_of_le ((roundUp_le hs hk.ge).trans hk.le)] at hi
    exact Nat.not_lt_zero _ hi
  exact ⟨Nat.unpair i, ⟨hn, hi.trans_le ((gap_bound hs _ t).trans (hs.monotone hn))⟩,
    Nat.pair_unpair i⟩

private theorem tests_flags (hs : StrictMono s) {S : Branch → Set ℕ} (hc : ClopenTests S) :
    ClopenTests (fun x => flags hs (S x)) := by
  intro k
  let n := (Nat.unpair k).1
  let f (x : Branch) (i : Fin (s n)) := code S x i.val
  have hf : Continuous f := continuous_pi fun i =>
    (continuous_apply i.val).comp ((continuous_code_iff S).mpr hc)
  let V : Set Branch := {x | k ∈ flags hs (S x)}
  have hv : V = f ⁻¹' (f '' V) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
    rintro x ⟨y, hy, eq⟩
    have h : Set.Iio (s n) ∩ S y = Set.Iio (s n) ∩ S x := by
      ext i
      refine and_congr_right fun hi => ?_
      rw [← code_true_iff, ← code_true_iff]
      exact iff_of_eq (congrArg (· = true) (congrFun eq ⟨i, hi⟩))
    change (Nat.unpair k).2 < gap hs (Set.Iio (s n) ∩ S x).ncard
    rw [← h]
    exact hy
  change IsClopen V
  rw [hv]
  exact (isClopen_discrete _).preimage hf

private def origin := pack Set.univ ∅
private def stop (s : ℕ → ℕ) (n : ℕ) := pack (Set.Iio (s n)) (stripe n (s n))
private def outsideRow (hs : StrictMono s) (t : Set ℕ) := pack t (flags hs t)

private theorem origin_inter {a : Set ℕ} (ha : a.Finite) (b : Set ℕ) :
    (origin ∩ pack a b).ncard = a.ncard := by
  rw [origin, pack_inter, Set.univ_inter, Set.empty_inter, pack_card ha Set.finite_empty,
    Set.ncard_empty, Nat.add_zero]

private theorem stops_inter (hs : StrictMono s) {m n : ℕ} (hne : m ≠ n) :
    (stop s m ∩ stop s n).ncard ∈ Set.range s := by
  have hdis : stripe m (s m) ∩ stripe n (s n) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ hi => hne (hi.1.1.symm.trans hi.2.1)
  rw [stop, stop, pack_inter, Set.Iio_inter_Iio, hdis,
    pack_card (Set.finite_Iio _) Set.finite_empty, Set.ncard_empty, Nat.add_zero, iio_card]
  exact ⟨min m n, hs.monotone.map_min⟩

private theorem mixed_inter (hs : StrictMono s) (n : ℕ) (t : Set ℕ) :
    (stop s n ∩ outsideRow hs t).ncard ∈ Set.range s := by
  rw [stop, outsideRow, pack_inter, stripe_flags,
    pack_card ((Set.finite_Iio _).inter_of_left _) (stripe_finite _ _), stripe_card,
    gap, Nat.add_sub_of_le (roundUp_ge hs _)]
  unfold roundUp
  exact Set.mem_range_self _

private def zeroBranch : Branch := fun _ => false
private def headZero (x : Branch) (n : ℕ) : Prop := ∀ j < n, x j = false
private def run (hs : StrictMono s) (x : Branch) : Set ℕ :=
  {i | headZero x (weightedDepth hs i)}
private def mark (s : ℕ → ℕ) (x : Branch) : Set ℕ :=
  {i | headZero x (Nat.unpair i).1 ∧ x (Nat.unpair i).1 = true ∧
    (Nat.unpair i).2 < s (Nat.unpair i).1}

private theorem headZero_clopen (n : ℕ) : IsClopen {x | headZero x n} := by
  have eq : {x | headZero x n} = levelWord n ⁻¹' {levelWord n zeroBranch} :=
    Set.ext fun _ => levelWord_eq_iff.symm
  rw [eq]
  exact (isClopen_discrete _).preimage (continuous_levelWord _)

private theorem tests_inside (hs : StrictMono s) :
    ClopenTests (fun x => pack (run hs x) (mark s x)) := by
  have a : ClopenTests (run hs) := fun _ => headZero_clopen _
  have b : ClopenTests (mark s) := by
    intro i
    by_cases hi : (Nat.unpair i).2 < s (Nat.unpair i).1
    · simp only [mark, Set.mem_ofPred_eq, hi, and_true]
      exact (headZero_clopen _).inter
        ((isClopen_discrete {true}).preimage (continuous_apply _))
    · simpa [mark, hi] using (isClopen_empty : IsClopen (∅ : Set Branch))
  exact tests_pack a b

private theorem first_one (hs : StrictMono s) {x : Branch} {n : ℕ}
    (h : headZero x n) (hn : x n = true) :
    pack (run hs x) (mark s x) = stop s n := by
  have r : run hs x = Set.Iio (s n) := by
    ext i
    change headZero x (weightedDepth hs i) ↔ i < s n
    rw [← weightedDepth_le_iff hs]
    constructor
    · intro hi
      exact le_of_not_gt fun hlt => by simpa [hn] using hi n hlt
    · exact fun hi j hj => h j (hj.trans_le hi)
  have m : mark s x = stripe n (s n) := by
    ext i
    constructor
    · rintro ⟨hz, ho, hj⟩
      have he := le_antisymm (le_of_not_gt (fun hlt => by simpa [hn] using hz n hlt))
        (le_of_not_gt (fun hlt => by simpa [ho] using h _ hlt))
      exact ⟨he, he ▸ hj⟩
    · rintro ⟨he, hj⟩
      change headZero x (Nat.unpair i).1 ∧ x (Nat.unpair i).1 = true ∧
        (Nat.unpair i).2 < s (Nat.unpair i).1
      rw [he]
      exact ⟨h, hn, hj⟩
  rw [r, m]
  rfl

private def rest (x : Branch) : Branch := fun j => x (j+1)

private def core (hs : StrictMono s) (T : Branch → Set ℕ) (x : Branch) :=
  if x 0 = false then pack (run hs (rest x)) (mark s (rest x)) else outsideRow hs (T (rest x))

private theorem core_tests (hs : StrictMono s) {T : Branch → Set ℕ} (hc : ClopenTests T) : ClopenTests (core hs T) := by
  have hh : IsClopen {x : Branch | x 0 = false} :=
    (isClopen_discrete {false}).preimage (continuous_apply 0)
  have ht : ClopenTests (fun x => T (rest x)) :=
    fun i => (hc i).preimage (continuous_pi fun j => continuous_apply (j+1))
  intro i
  have eq : {x | i ∈ core hs T x} =
      ({x : Branch | x 0 = false} ∩ {x | i ∈ pack (run hs (rest x)) (mark s (rest x))}) ∪
      ({x : Branch | x 0 = false}ᶜ ∩ {x | i ∈ outsideRow hs (T (rest x))}) := by
    ext x
    by_cases h : x 0 = false <;> simp [core, h]
  rw [eq]
  have hrest : Continuous rest := continuous_pi fun j => continuous_apply (j+1)
  exact (hh.inter ((tests_inside hs i).preimage hrest)).union
    (hh.compl.inter (tests_pack ht (tests_flags hs ht) i))

private theorem core_zero (hs : StrictMono s) (T : Branch → Set ℕ) : core hs T zeroBranch = origin := by
  have r : run hs zeroBranch = Set.univ :=
    Set.eq_univ_of_forall fun _ _ _ => rfl
  have m : mark s zeroBranch = ∅ := by ext n; simp [mark, zeroBranch]
  rw [core, ite_eq_left (show zeroBranch 0 = false from rfl), show rest zeroBranch = zeroBranch from rfl, r, m]
  rfl

private theorem core_nonzero (hs : StrictMono s) (T : Branch → Set ℕ) {x : Branch}
    (hx : x ≠ zeroBranch) :
    (∃ n, core hs T x = stop s n ∧ headZero x (n+1) ∧ x (n+1) = true) ∨
    (∃ b, core hs T x = outsideRow hs (T b) ∧ x 0 = true) := by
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
    have hx' : rest x n = true := Bool.eq_true_of_not_eq_false hn
    refine Or.inl ⟨n, first_one hs h hx', ?_, hx'⟩
    intro j hj
    cases j with
    | zero => exact h0
    | succ i => exact h i (Nat.lt_of_succ_lt_succ hj)
  · rename_i h0
    exact Or.inr ⟨_, rfl, Bool.eq_true_of_not_eq_false h0⟩

private theorem shared_prefix {x y : Branch} {n : ℕ} (hx : x n = true) (hy : y n = true)
    (hb : ∀ i < n, x i = y i) : ¬ Disjoint (offPath zeroBranch x) (offPath zeroBranch y) := by
  have eq : node x (n+1) = node y (n+1) := by
    unfold node
    apply congrArg List.ofFn
    funext i
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hi | hi
    · exact hb i.val hi
    · exact (show x i.val = y i.val by rw [hi, hx, hy])
  have hnot : treeIndex (node x (n+1)) ∉ path treeIndex zeroBranch := by
    intro h
    have he := mem_cylinder_iff.mp ((label_mem_path_iff treeIndex _ zeroBranch).mp h)
    rw [length_node] at he
    have hfalse : false = x n := congrFun (List.ofFn_injective he) ⟨n, Nat.lt_succ_self n⟩
    exact Bool.false_ne_true (hfalse.trans hx)
  exact fun h => Set.disjoint_left.mp h ⟨⟨n+1, rfl⟩, hnot⟩
    ⟨⟨n+1, congrArg treeIndex eq.symm⟩, hnot⟩

private theorem core_pairs (hs : StrictMono s) {T : Branch → Set ℕ}
    (hf : ∀ b, (T b).Finite) (he : ∀ b, (T b).ncard ∈ Set.range s)
    (x y : Branch) (hne : x ≠ y) :
    (core hs T x ∩ core hs T y).Finite ∧
    (Disjoint (offPath zeroBranch x) (offPath zeroBranch y) →
      (core hs T x ∩ core hs T y).ncard ∈ Set.range s) := by
  have fin (u : Branch) (hu : u ≠ zeroBranch) : (core hs T u).Finite := by
    rcases core_nonzero hs T hu with ⟨n, hn, _⟩ | ⟨b, hb, _⟩
    · rw [hn]
      exact pack_finite (Set.finite_Iio _) (stripe_finite _ _)
    · rw [hb]
      exact pack_finite (hf b) (flags_finite hs (hf b) (he b))
  have cen (u : Branch) (hu : u ≠ zeroBranch) :
      (origin ∩ core hs T u).ncard ∈ Set.range s := by
    rcases core_nonzero hs T hu with ⟨n, hn, _⟩ | ⟨b, hb, _⟩
    · rw [hn, stop, origin_inter (Set.finite_Iio _), iio_card]
      exact Set.mem_range_self _
    · rw [hb, outsideRow, origin_inter (hf b)]
      exact he b
  by_cases hx : x = zeroBranch
  · subst x
    rw [core_zero]
    exact ⟨(fin y hne.symm).inter_of_right _, fun _ => cen y hne.symm⟩
  refine ⟨(fin x hx).inter_of_left _, ?_⟩
  intro hd
  by_cases hy : y = zeroBranch
  · rw [hy, core_zero, Set.inter_comm]
    exact cen x hx
  rcases core_nonzero hs T hx with ⟨m, hm, hx0, hx1⟩ | ⟨a, ha, ha1⟩ <;>
    rcases core_nonzero hs T hy with ⟨n, hn, hy0, hy1⟩ | ⟨b, hb, hb1⟩
  · rw [hm, hn]
    apply stops_inter hs
    rintro rfl
    exact shared_prefix hx1 hy1 (fun i hi => (hx0 i hi).trans (hy0 i hi).symm) hd
  · rw [hm, hb]
    exact mixed_inter hs _ _
  · rw [ha, hn, Set.inter_comm]
    exact mixed_inter hs _ _
  · exact (shared_prefix ha1 hb1 (fun _ hi => (Nat.not_lt_zero _ hi).elim) hd).elim

/-- Every allowed size occurs at the central member. Pairs whose off-center
paths are disjoint already have allowed sizes, and all pairs of distinct
branches have finite intersections. The outside traces are unchanged. -/
theorem exists_sized_core {S : Set ℕ} (hS : S.Infinite) (T : Branch → Set ℕ)
    (hc : ClopenTests T) (hf : ∀ b, (T b).Finite) (he : ∀ b, (T b).ncard ∈ S) :
    ∃ (C : Branch → Set ℕ) (a : ℕ ↪ ℕ) (z : Branch),
      z 0 = false ∧ ClopenTests C ∧ C z = Set.range a ∧
      (∀ y : Branch, y 0 ≠ false → ∀ i, a i ∈ C y ↔ i ∈ T (fun j => y (j+1))) ∧
      (∀ x y, x ≠ y → (C x ∩ C y).Finite) ∧
      (∀ x y, x ≠ y → Disjoint (offPath z x) (offPath z y) → (C x ∩ C y).ncard ∈ S) ∧
      ∀ n ∈ S, ∃ y, z ≠ y ∧ (C z ∩ C y).ncard = n := by
  let s := Nat.nth (fun m => m ∈ S)
  have hs : StrictMono s := Nat.nth_strictMono (p := fun m => m ∈ S) hS
  have hr : Set.range s = S := Nat.range_nth_of_infinite (p := fun m => m ∈ S) hS
  rw [← hr] at he ⊢
  have hp := core_pairs hs hf he
  refine ⟨core hs T, firstTag, zeroBranch, rfl, core_tests hs hc, ?_, ?_,
    fun x y hne => (hp x y hne).1, fun x y hne => (hp x y hne).2, ?_⟩
  · simp [core_zero, origin, pack]
  · intro y hy i
    rw [core, ite_eq_right hy]
    exact mem_first _ _ _
  · rintro _ ⟨n, rfl⟩
    let b : Branch := fun j => decide (j = n)
    let y : Branch := fun j => Nat.casesOn j false b
    have h : headZero b n := fun j hj => by simp [b, hj.ne]
    have hy : b n = true := by simp [b]
    refine ⟨y, fun e => Bool.false_ne_true ((show false = b n from congrFun e (n+1)).trans hy), ?_⟩
    rw [core_zero, core, ite_eq_left (show y 0 = false from rfl), show rest y = b from rfl,
      first_one hs h hy, stop, origin_inter (Set.finite_Iio _), iio_card]

end InfiniteFamilies
