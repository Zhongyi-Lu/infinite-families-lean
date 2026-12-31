import InfiniteFamilies.Split
import InfiniteFamilies.Bounds

/-!
Width under gluing. The second copy receives W as a constant set in the
first coordinate. Projection removes constant labels in that copy. For
the converse, a first-copy certificate must fail on W, while every
second-copy certificate fails on the empty set.
-/

namespace InfiniteFamilies

private theorem target_clopen : IsClopen {x : Branch | x 0 = false} :=
  (isClopen_discrete {false}).preimage (continuous_apply 0)

private theorem preimage_card_le (a : ℕ ↪ ℕ) (D : Finset ℕ) :
    (D.preimage a a.injective.injOn).card ≤ D.card :=
  Finset.card_le_card_of_injOn a (fun _ hi => Finset.mem_preimage.mp hi) a.injective.injOn

private theorem pull_cover {C A : Branch → Set ℕ} {D : Finset ℕ} {k : ℕ}
    (hc : Continuous (code C)) (ha : Continuous (code A))
    (tag : ℕ ↪ ℕ) (p : Branch → Branch) (hz : ∀ x, p x 0 = x 0)
    (mem : ∀ x i, tag i ∈ C (p x) ↔ i ∈ A x)
    (other : ∀ x y i, i ∈ C (p x) → i ∈ Set.range tag ∨ i ∈ C (p y))
    (h : PositiveCover C {x | x 0 = false} D k) :
    PositiveCover A {x | x 0 = false} (D.preimage tag tag.injective.injOn) k := by
  apply (positiveCover_iff ha target_clopen).mpr
  intro x hx
  obtain ⟨s, hs, hd, hsub, cert⟩ := (positiveCover_iff hc target_clopen).mp h (p x)
    ((hz x).trans hx)
  let t := s.preimage tag tag.injective.injOn
  have tm (i : ℕ) : i ∈ t ↔ tag i ∈ s := Finset.mem_preimage
  refine ⟨t, (preimage_card_le tag s).trans hs, Finset.disjoint_left.mpr ?_,
    fun i hi => (mem x i).mp (hsub ((tm i).mp hi)), ?_⟩
  · exact fun i hi hD => Finset.disjoint_left.mp hd ((tm i).mp hi) (Finset.mem_preimage.mp hD)
  · intro y hy
    have he : (s : Set ℕ) ⊆ C (p y) := by
      intro i hi
      rcases other x y i (hsub hi) with ⟨j, rfl⟩ | hmem
      · exact (mem y j).mpr (hy ((tm j).mpr hi))
      · exact hmem
    exact (hz y).symm.trans (cert _ he)

private theorem nonempty_certificate {A : Branch → Set ℕ} {t : Finset ℕ}
    (cert : ∀ y, (t : Set ℕ) ⊆ A y → y ∈ {x | x 0 = false}) : t.Nonempty := by
  apply Finset.ne_empty_iff_nonempty.mp
  intro hem
  have bad : true = false := cert (fun _ => true) (by simp [hem])
  contradiction

private theorem avoid_constants {F : Branch → Set ℕ} {W : Set ℕ} {z : Branch}
    (hc : Continuous (code F)) (hw : W.Finite)
    (ha : ∃ y : Branch, y 0 ≠ false ∧ F z ∩ W ⊆ F y)
    (extra : ∀ x, x ≠ z → ∀ D : Finset ℕ, ∃ i ∈ F x, i ∉ D ∧ ∀ y, i ∈ F y → x 0 = y 0)
    {D : Finset ℕ} {k : ℕ} (h : PositiveCover F {x | x 0 = false} D k)
    (x : Branch) (hx : x 0 = false) :
    ∃ t : Finset ℕ, t.card ≤ k ∧ Disjoint t D ∧ (t : Set ℕ) ⊆ F x ∧
      (∀ y, (t : Set ℕ) ⊆ F y → y ∈ {u | u 0 = false}) ∧ ¬ (t : Set ℕ) ⊆ W := by
  obtain ⟨s, hs, hd, hsub, cert⟩ := (positiveCover_iff hc target_clopen).mp h x hx
  by_cases he : x = z
  · subst x
    obtain ⟨y, hy, hm⟩ := ha
    exact ⟨s, hs, hd, hsub, cert, fun hsw =>
      hy (cert y (fun _ hi => hm ⟨hsub hi, hsw hi⟩))⟩
  · obtain ⟨i, hi, hiD, side⟩ := extra x he (D ∪ hw.toFinset)
    have pos := (Finset.one_le_card.mpr (nonempty_certificate cert)).trans hs
    have hmem : i ∈ ({i} : Finset ℕ) := Finset.mem_singleton_self i
    refine ⟨{i}, by simpa using pos, Finset.disjoint_singleton_left.mpr ?_, ?_,
      fun y hy => (side y (hy hmem)).symm.trans hx, ?_⟩
    · exact fun hD => hiD (Finset.mem_union_left _ hD)
    · simpa only [Finset.coe_singleton, Set.singleton_subset_iff] using hi
    · exact fun hW => hiD (Finset.mem_union_right _ (hw.mem_toFinset.mpr (hW hmem)))

private theorem map_disjoint {t D : Finset ℕ} (a : ℕ ↪ ℕ)
    (hd : Disjoint t (D.preimage a a.injective.injOn)) : Disjoint (t.map a) D := by
  apply Finset.disjoint_left.mpr
  intro i hi hD
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
  exact Finset.disjoint_left.mp hd hj (Finset.mem_preimage.mpr hD)

/-- A deletion restricts separately to the two label copies. The optimal
width on the glued model is the maximum of the two restricted widths. -/
theorem glued_cover_iff {F G : Branch → Set ℕ} {W : Set ℕ} {z : Branch}
    (hc : Continuous (code F)) (hg : Continuous (code G)) (hj : Continuous (code (glued F G W)))
    (hw : W.Finite) (ha : ∃ y : Branch, y 0 ≠ false ∧ F z ∩ W ⊆ F y)
    (extra : ∀ x, x ≠ z → ∀ D : Finset ℕ, ∃ i ∈ F x, i ∉ D ∧ ∀ y, i ∈ F y → x 0 = y 0)
    (D : Finset ℕ) (k : ℕ) :
    PositiveCover (glued F G W) {x | x 0 = false} D k ↔
      PositiveCover F {x | x 0 = false} (D.preimage firstTag firstTag.injective.injOn) k ∧
      PositiveCover G {x | x 0 = false} (D.preimage secondTag secondTag.injective.injOn) k := by
  constructor
  · intro h
    constructor
    · refine pull_cover hj hc firstTag (putSecond false) (putSecond_zero _) ?_ ?_ h
      · intro x i
        rw [glued_left, mem_first]
      · intro x y i hi
        rw [glued_left] at hi
        rcases hi with ⟨j, _, he⟩ | ⟨_, he, _⟩
        · exact Or.inl ⟨j, he⟩
        · exact he.elim
    · refine pull_cover hj hg secondTag (putSecond true) (putSecond_zero _) ?_ ?_ h
      · intro x i
        rw [glued_right, mem_second]
      · intro x y i hi
        rw [glued_right] at hi ⊢
        rcases hi with hW | ⟨j, _, he⟩
        · exact Or.inr (Or.inl hW)
        · exact Or.inl ⟨j, he⟩
  · rintro ⟨left, right⟩
    apply (positiveCover_iff hj target_clopen).mpr
    intro x hx
    rcases split_cases x with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · obtain ⟨t, ht, hd, hsub, cert, avoid⟩ :=
        avoid_constants hc hw ha extra left a hx
      refine ⟨t.map firstTag, by simpa using ht, map_disjoint _ hd, ?_, ?_⟩
      · rw [glued_left, Finset.coe_map, Set.image_subset_iff]
        exact fun _ hi => (mem_first _ _ _).mpr (hsub hi)
      · intro y hy
        rcases split_cases y with ⟨b, rfl⟩ | ⟨b, rfl⟩
        · rw [glued_left, Finset.coe_map, Set.image_subset_iff] at hy
          exact cert b (fun _ hi => (mem_first _ _ _).mp (hy hi))
        · rw [glued_right, Finset.coe_map, Set.image_subset_iff] at hy
          exact (avoid (fun _ hi => (mem_first _ _ _).mp (hy hi))).elim
    · obtain ⟨t, ht, hd, hsub, cert⟩ := (positiveCover_iff hg target_clopen).mp right a hx
      refine ⟨t.map secondTag, by simpa using ht, map_disjoint _ hd, ?_, ?_⟩
      · rw [glued_right, Finset.coe_map, Set.image_subset_iff]
        exact fun _ hi => (mem_second _ _ _).mpr (hsub hi)
      · intro y hy
        rcases split_cases y with ⟨b, rfl⟩ | ⟨b, rfl⟩
        · rw [glued_left, Finset.coe_map, Set.image_subset_iff] at hy
          obtain ⟨i, hi⟩ := nonempty_certificate cert
          exact ((mem_second _ _ _).mp (hy hi)).elim
        · rw [glued_right, Finset.coe_map, Set.image_subset_iff] at hy
          exact cert b (fun _ hi => (mem_second _ _ _).mp (hy hi))

private theorem preimage_map (a : ℕ ↪ ℕ) (D : Finset ℕ) :
    (D.map a).preimage a a.injective.injOn = D := by
  ext i
  simp

/-- The whole deletion budget can be spent on either component. -/
theorem glued_robust_iff {F G : Branch → Set ℕ} {W : Set ℕ} {z : Branch}
    (hc : Continuous (code F)) (hg : Continuous (code G)) (hj : Continuous (code (glued F G W)))
    (hw : W.Finite) (ha : ∃ y : Branch, y 0 ≠ false ∧ F z ∩ W ⊆ F y)
    (extra : ∀ x, x ≠ z → ∀ D : Finset ℕ, ∃ i ∈ F x, i ∉ D ∧ ∀ y, i ∈ F y → x 0 = y 0)
    (r k : ℕ) :
    RobustWidth (glued F G W) {x | x 0 = false} r k ↔
      RobustWidth F {x | x 0 = false} r k ∧ RobustWidth G {x | x 0 = false} r k := by
  have localLaw := glued_cover_iff hc hg hj hw ha extra
  constructor
  · intro h
    constructor
    · intro D hd
      have cover := ((localLaw _ _).mp (h (D.map firstTag) (by simpa using hd))).1
      rwa [preimage_map] at cover
    · intro D hd
      have cover := ((localLaw _ _).mp (h (D.map secondTag) (by simpa using hd))).2
      rwa [preimage_map] at cover
  · rintro ⟨hf, hg'⟩ D hd
    exact (localLaw D k).mpr ⟨hf _ ((preimage_card_le _ D).trans hd),
      hg' _ ((preimage_card_le _ D).trans hd)⟩

end InfiniteFamilies
