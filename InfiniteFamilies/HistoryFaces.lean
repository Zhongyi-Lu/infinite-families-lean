import InfiniteFamilies.CombinatorialDual
import InfiniteFamilies.SaturatedOperators
import InfiniteFamilies.HistoryEstimates

/-! A node records the level, all earlier successful nodes and the
current label. The family has a separate cardinality bound at each point. -/
namespace InfiniteFamilies.Coordinate.History
open Finset Filter Topology
open scoped Classical lp
noncomputable section
variable {s t h : Finset ℕ} {i j k n N : ℕ} {x g : ℕ → ℝ} {a b : ℝ}

def size (n : ℕ) := 2^(n+4)

theorem size_pos (n) : 0 < size n := by unfold size; positivity

def node (n : ℕ) (h : Finset ℕ) (j : ℕ) :=
  Nat.pair n (Nat.pair (Encodable.encode h) j)

def level (i : ℕ) := (Nat.unpair i).1
def label (i : ℕ) := (Nat.unpair (Nat.unpair i).2).2

theorem level_node (n h j) : level (node n h j) = n := by simp [level,node]
theorem label_node (n h j) : label (node n h j) = j := by simp [label,node]

theorem node_inj (e : node n h j = node k s i) : n = k ∧ h = s ∧ j = i := by
  simp only [node,Nat.pair_eq_pair] at e
  exact ⟨e.1,Encodable.encode_injective e.2.1,e.2.2⟩

def states : ℕ → Finset (Finset ℕ)
  | 0 => {∅}
  | n+1 => states n ∪ (states n).biUnion fun h =>
    (range (size n)).image fun j => insert (node n h j) h

theorem stay (a : h ∈ states n) : h ∈ states (n+1) := by
  rw [states]
  exact mem_union_left _ a

theorem jump (a : h ∈ states n) (b : j ∈ range (size n)) :
    insert (node n h j) h ∈ states (n+1) := by
  rw [states]
  exact mem_union_right _ (mem_biUnion.mpr ⟨h,a,mem_image_of_mem _ b⟩)

theorem state_induction {C : Finset ℕ → Prop} (start : C ∅)
    (step : ∀ n h j, h ∈ states n → j ∈ range (size n) → C h → C (insert (node n h j) h))
    (a : h ∈ states n) : C h := by
  induction n generalizing h with
  | zero =>
    rw [states,mem_singleton] at a
    exact a.symm ▸ start
  | succ n ih =>
    rw [states] at a
    rcases mem_union.mp a with b|b
    · exact ih b
    obtain ⟨s,hs,l⟩ := mem_biUnion.mp b
    obtain ⟨j,hj,rfl⟩ := mem_image.mp l
    exact step _ _ _ hs hj (ih hs)

theorem earlier (a : h ∈ states n) (m : i ∈ h) : level i < n := by
  induction n generalizing h with
  | zero => simp [states] at a; simp [a] at m
  | succ n ih =>
    rw [states] at a
    rcases mem_union.mp a with b|b
    · exact Nat.lt_succ_of_lt (ih b m)
    obtain ⟨s,hs,l⟩ := mem_biUnion.mp b
    obtain ⟨j,hj,rfl⟩ := mem_image.mp l
    rcases mem_insert.mp m with rfl|e
    · simp [level_node]
    exact Nat.lt_succ_of_lt (ih hs e)

theorem fresh (a : h ∈ states n) (j) : node n h j ∉ h := by
  intro e
  simpa [level_node] using earlier a e

def family : Set (Finset ℕ) :=
  {s | s.card ≤ 1 ∨ ((∃ n, ∃ h ∈ states n, s ⊆ h) ∧ ∀ i ∈ s, s.card ≤ 4^(level i))}

theorem cover : FullCover family := by
  refine ⟨fun _ => Or.inl (by simp),?_⟩
  rintro s (e|⟨⟨n,h,m,g⟩,b⟩) t sub
  · exact Or.inl ((card_le_card sub).trans e)
  exact Or.inr ⟨⟨n,h,m,sub.trans g⟩,fun i hi => (card_le_card sub).trans (b i (sub hi))⟩

theorem local_size : Dual.LocalSize family := by
  intro i
  refine ⟨4^(level i),?_⟩
  rintro s (a|⟨_,b⟩) hi
  · exact a.trans (Nat.one_le_pow _ _ (by decide))
  exact b _ hi

theorem closed : IsClosed (plot family) := by
  apply isClosed_of_closure_subset
  intro v hv
  have fin : (bits v).Finite := by
    by_contra inf
    obtain ⟨i,hi⟩ := Set.Infinite.nonempty inf
    obtain ⟨m,l⟩ := local_size i
    obtain ⟨A,sub,f,c⟩ := Set.Infinite.exists_subset_ncard_eq inf (m+1)
    obtain ⟨s,rfl⟩ := f.exists_finset_coe
    rw [Set.ncard_coe_finset] at c
    have e : insert i s ∈ family := by
      apply (plot_iff cover _).mp hv
      rw [coe_insert]
      exact Set.insert_subset hi sub
    have b := (card_le_card (subset_insert i s)).trans (l _ e (mem_insert_self _ _))
    omega
  obtain ⟨s,e⟩ := fin.exists_finset_coe
  exact ⟨s,(plot_iff cover _).mp hv s e.subset,e.symm⟩

end
end InfiniteFamilies.Coordinate.History
