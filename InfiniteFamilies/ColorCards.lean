import InfiniteFamilies.SimultaneousProjection

/-! Growing finite levels with n+1 colored copies of each label. Unused natural
numbers are placed one per level and given a default label. -/
namespace InfiniteFamilies.Coordinate.ColorStars
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure
variable {n i j k l : ℕ} {s t : Finset ℕ}

def width (n : ℕ) := (n+1)^2
def vertices (n) := range (width n + (n+1))
def cards (n) := (vertices n).powersetCard (width n)

def code (n : ℕ) (s : Finset ℕ) (i : ℕ) :=
  Nat.pair n (Nat.pair (Encodable.encode s) i)

def valid (k n : ℕ) :=
  ((cards n) ×ˢ (range k)).image (fun u => code n u.1 u.2)

theorem valid_code (h : s ∈ cards n) (p : i < k) : code n s i ∈ valid k n :=
  mem_image.mpr ⟨(s,i),mem_product.mpr ⟨h,mem_range.mpr p⟩,rfl⟩

theorem index (h : i ∈ valid k n) : (Nat.unpair i).1 = n := by
  obtain ⟨⟨s,l⟩,_,rfl⟩ := mem_image.mp h
  simp [code]

def deck (n : ℕ) := valid (n+1) n

def extra (n : ℕ) := if ∃ j, n ∈ deck j then (∅ : Finset ℕ) else {n}

theorem in_extra (h : i ∈ extra n) : i = n ∧ ∀ j, i ∉ deck j := by
  unfold extra at h
  split at h
  · simp at h
  next e =>
    obtain rfl := mem_singleton.mp h
    exact ⟨rfl,not_exists.mp e⟩

def levels : Partition where
  D n := deck n ∪ extra n
  apart := by
    intro n j ne
    apply disjoint_left.mpr
    intro i a b
    rcases mem_union.mp a with v|v <;> rcases mem_union.mp b with w|w
    · exact ne ((index v).symm.trans (index w))
    · exact (in_extra w).2 _ v
    · exact (in_extra v).2 _ w
    · exact ne ((in_extra v).1.symm.trans (in_extra w).1)
  covers := by
    intro i
    by_cases h : ∃ j, i ∈ deck j
    · obtain ⟨j,m⟩ := h
      exact ⟨j,mem_union_left _ m⟩
    exact ⟨i,mem_union_right _ (by simp [extra,h])⟩

theorem at_level (h : s ∈ cards n) (p : i < n+1) : code n s i ∈ levels.D n :=
  mem_union_left _ (valid_code h p)

def color (k i : ℕ) := (Nat.unpair (Nat.unpair i).2).2 % k
def hand (n i : ℕ) :=
  let s := (Encodable.decode (α := Finset ℕ) (Nat.unpair (Nat.unpair i).2).1).getD ∅
  if s ∈ cards n then s else range (width n)

theorem width_pos (n) : 0 < width n := by unfold width; positivity

theorem hand_valid (n i) : hand n i ∈ cards n := by
  unfold hand
  dsimp only
  split
  · assumption
  exact mem_powersetCard.mpr ⟨range_mono (le_self_add),card_range _⟩

theorem hand_code (h : s ∈ cards n) (i) : hand n (code n s i) = s := by
  simp [hand,code,Encodable.encodek,h]

theorem color_code (h : i < k) (n s) : color k (code n s i) = i := by
  simp [color,code,Nat.mod_eq_of_lt h]

def family (r : ℕ → ℕ) : Set (Finset ℕ) :=
  {s | ∀ n, (∃ v, ∀ i ∈ levels.D n ∩ s, v ∈ hand n i) ∨
    (∃ c : Finset ℕ, c.card ≤ r n ∧ ∀ i ∈ levels.D n ∩ s, color (n+1) i ∈ c)}

theorem cover (r) : FullCover (family r) := by
  constructor
  · intro i n
    have d := (mem_powersetCard.mp (hand_valid n i)).2
    obtain ⟨v,h⟩ := card_pos.mp ((width_pos n).trans_le d.ge : 0 < (hand n i).card)
    exact Or.inl ⟨v,fun j hj => by rwa [mem_singleton.mp (mem_inter.mp hj).2]⟩
  intro s m t d n
  have sub := inter_subset_inter (Subset.refl (levels.D n)) d
  rcases m n with ⟨v,b⟩|⟨c,l,b⟩
  · exact Or.inl ⟨v,fun i hi => b i (sub hi)⟩
  · exact Or.inr ⟨c,l,fun i hi => b i (sub hi)⟩

theorem independent (r) : Independent (family r) levels := by
  intro s h j
  simpa [← inter_assoc] using h j j

end
end InfiniteFamilies.Coordinate.ColorStars
