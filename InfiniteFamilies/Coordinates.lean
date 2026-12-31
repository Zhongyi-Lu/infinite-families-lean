import InfiniteFamilies.Positive
import Mathlib.Data.Set.Card

/-!
Common coordinates for the two spectrum constructions. The two injections
place arbitrary label sets on disjoint copies of ℕ. Outside a distinguished
path, prefix labels give infinitely many single tests for the correct half.
-/

namespace InfiniteFamilies

def firstTag : ℕ ↪ ℕ := ⟨fun i => 2*i, by intro i j h; dsimp at h; omega⟩
def secondTag : ℕ ↪ ℕ := ⟨fun i => 2*i+1, by intro i j h; dsimp at h; omega⟩

private theorem different (i j : ℕ) : firstTag i ≠ secondTag j := by
  change 2*i ≠ 2*j+1
  omega

def pack (A B : Set ℕ) : Set ℕ := (firstTag '' A) ∪ (secondTag '' B)

theorem pack_finite {A B : Set ℕ} (a : A.Finite) (b : B.Finite) :
    (pack A B).Finite := (a.image _).union (b.image _)

theorem mem_first (A B : Set ℕ) (i : ℕ) : firstTag i ∈ pack A B ↔ i ∈ A := by
  constructor
  · rintro (⟨j, hj, h⟩ | ⟨j, _, h⟩)
    · exact firstTag.injective h ▸ hj
    · exact (different i j h.symm).elim
  · exact fun h => Or.inl ⟨i, h, rfl⟩

theorem mem_second (A B : Set ℕ) (i : ℕ) : secondTag i ∈ pack A B ↔ i ∈ B := by
  constructor
  · rintro (⟨j, _, h⟩ | ⟨j, hj, h⟩)
    · exact (different j i h).elim
    · exact secondTag.injective h ▸ hj
  · exact fun h => Or.inr ⟨i, h, rfl⟩

private theorem splitTag (i : ℕ) : (∃ j, i = firstTag j) ∨ ∃ j, i = secondTag j := by
  change (∃ j, i = 2*j) ∨ ∃ j, i = 2*j+1
  by_cases h : i % 2 = 0
  · exact Or.inl ⟨i/2, by omega⟩
  · exact Or.inr ⟨i/2, by omega⟩

theorem pack_inter (a b c d : Set ℕ) :
    pack a b ∩ pack c d = pack (a ∩ c) (b ∩ d) := by
  ext i
  rcases splitTag i with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> simp [mem_first, mem_second]

theorem pack_card {a b : Set ℕ} (ha : a.Finite) (hb : b.Finite) :
    (pack a b).ncard = a.ncard + b.ncard := by
  have dis : Disjoint (firstTag '' a) (secondTag '' b) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, _, rfl⟩ ⟨j, _, h⟩
    exact different i j h.symm
  rw [pack, Set.ncard_union_eq dis (ha.image _) (hb.image _),
    Set.ncard_image_of_injective _ firstTag.injective, Set.ncard_image_of_injective _ secondTag.injective]

def ClopenTests (A : Branch → Set ℕ) : Prop := ∀ i, IsClopen {x | i ∈ A x}

theorem tests_pack {A B : Branch → Set ℕ} (a : ClopenTests A) (b : ClopenTests B) :
    ClopenTests (fun x => pack (A x) (B x)) := by
  intro i
  rcases splitTag i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simpa only [mem_first] using a j
  · simpa only [mem_second] using b j

def treeIndex : List Bool ↪ ℕ := ⟨Encodable.encode, Encodable.encode_injective⟩
def offPath (z x : Branch) : Set ℕ := path treeIndex x \ path treeIndex z

theorem offPath_infinite {z x : Branch} (hx : x ≠ z) : (offPath z x).Infinite := by
  apply ((path_infinite treeIndex x).sdiff (path_finite_inter treeIndex hx)).mono
  exact fun _ h => ⟨h.1, fun he => h.2 ⟨h.1, he⟩⟩

theorem offPath_clopen (z : Branch) (i : ℕ) : IsClopen {x | i ∈ offPath z x} := by
  by_cases h : i ∈ path treeIndex z
  · simp [offPath, h, isClopen_empty]
  · simpa [offPath, h] using isClopen_path_test treeIndex i

theorem offPath_side {z x y : Branch} {i : ℕ}
    (hx : i ∈ offPath z x) (hy : i ∈ offPath z y) : x 0 = y 0 := by
  obtain ⟨⟨n, rfl⟩, hn⟩ := hx
  have hn0 : 0 < n := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    exact hn ⟨0, by simp [node]⟩
  have he := mem_cylinder_iff.mp ((label_mem_path_iff treeIndex _ y).mp hy.1)
  rw [length_node] at he
  exact (congrFun (List.ofFn_injective he) ⟨0, hn0⟩).symm

/-- If every other point admits a surviving single label identifying its half,
only the distinguished point can require a longer certificate. -/
theorem positiveCover_of_center (T F : Branch → Set ℕ) (e : ℕ ↪ ℕ) (z : Branch)
    (hz : z 0 = false) (hc : Continuous (code F)) (hcenter : F z = Set.range e)
    (htr : ∀ y : Branch, y 0 ≠ false → ∀ i, e i ∈ F y ↔ i ∈ T (fun j => y (j+1)))
    (hextra : ∀ x, x ≠ z → ∀ D : Finset ℕ, ∃ i ∈ F x, i ∉ D ∧ ∀ y, i ∈ F y → x 0 = y 0)
    (D : Finset ℕ) (k : ℕ) :
    PositiveCover F {x | x 0 = false} D k ↔ ∃ t : Finset ℕ, t.card ≤ k ∧
      (∀ i ∈ t, e i ∉ D) ∧ ∀ b, ¬ (t : Set ℕ) ⊆ T b := by
  have hu : IsClopen {x : Branch | x 0 = false} :=
    (isClopen_discrete {false}).preimage (continuous_apply 0)
  rw [positiveCover_iff hc hu]
  constructor
  · intro h
    obtain ⟨s, hk, hd, hs, hcert⟩ := h z hz
    rw [hcenter] at hs
    let t := s.preimage e e.injective.injOn
    have maps (i : ℕ) : i ∈ t ↔ e i ∈ s := Finset.mem_preimage
    refine ⟨t, (Finset.card_le_card_of_injOn e
      (fun i hi => (maps i).mp hi) e.injective.injOn).trans hk,
      fun i hi => Finset.disjoint_left.mp hd ((maps i).mp hi), ?_⟩
    intro b hb
    let y : Branch := fun n => Nat.casesOn n true b
    have hy : y 0 ≠ false := by change true ≠ false; decide
    apply hy
    apply hcert y
    intro j hj
    obtain ⟨i, rfl⟩ := hs hj
    exact (htr y hy i).mpr (hb ((maps i).mpr hj))
  · rintro ⟨t, ht, hd, hbad⟩ x hx
    by_cases hx' : x = z
    · refine ⟨t.image e, Finset.card_image_le.trans ht, ?_, ?_, ?_⟩
      · apply Finset.disjoint_left.mpr
        intro j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        exact hd i hi
      · rw [hx', hcenter, Finset.coe_image]
        exact Set.image_subset_range _ _
      · intro y hy
        by_contra hn
        apply hbad (fun j => y (j + 1))
        exact fun i hi => (htr y hn i).mp (hy (Finset.mem_image_of_mem e hi))
    · have hne : t.Nonempty := Finset.ne_empty_iff_nonempty.mp fun he =>
        hbad z (by simp [he])
      have hk := (Finset.one_le_card.mpr hne).trans ht
      obtain ⟨i, hi, hiD, hside⟩ := hextra x hx' D
      refine ⟨{i}, by simpa using hk, Finset.disjoint_singleton_left.mpr hiD,
        ?_, fun y hy => (hside y (hy (Finset.mem_singleton_self _))).symm.trans hx⟩
      simpa only [Finset.coe_singleton, Set.singleton_subset_iff] using hi

end InfiniteFamilies
