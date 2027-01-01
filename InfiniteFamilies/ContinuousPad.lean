import InfiniteFamilies.InterpolationLayer
import InfiniteFamilies.Levels

/-!
Continuous padding for an arbitrary infinite spectrum. Each true input
bit advances the spectral rank once, even if its label was already used
as padding. Newly added labels lie strictly beyond the current position,
so each output bit is determined by the corresponding input prefix.
-/

namespace InfiniteFamilies

variable {S P : Set ℕ}

/-- A finite extension rule using labels from the pool beyond the cutoff. -/
private theorem pad_rule (hp : P.Infinite) (F : Finset ℕ) (d n : ℕ) :
    ∃ G : Finset ℕ, F ⊆ G ∧ (F.card ≤ n → G.card = n) ∧
      ∀ i ∈ G, i ∈ F ∨ (i ∈ P ∧ d ≤ i) := by
  obtain ⟨T, sub, size⟩ :=
    (hp.sdiff (F.finite_toSet.union (Set.finite_Iio d))).exists_subset_card_eq (n - F.card)
  have dis : Disjoint F T := Finset.disjoint_left.mpr fun _ h h' => (sub h').2 (Or.inl h)
  refine ⟨F ∪ T, Finset.subset_union_left, fun le => ?_, fun i hi => ?_⟩
  · rw [Finset.card_union_of_disjoint dis, size, Nat.add_sub_of_le le]
  · exact (Finset.mem_union.mp hi).imp_right fun h =>
      ⟨(sub h).1, le_of_not_gt fun lt => (sub h).2 (Or.inr lt)⟩

/-- One continuous map works simultaneously at every finite support size.
The output on an n-point input has exactly the nth permitted size,
starting with index zero. -/
theorem exists_continuous_pad_exact (hS : S.Infinite) (hp : P.Infinite) (d : ℕ) :
    ∃ U : Branch → Set ℕ, Continuous (code U) ∧
      (∀ b : Branch, {i | b i = true} ⊆ U b) ∧
      (∀ b : Branch, ∀ i ∈ U b, b i = true ∨ (i ∈ P ∧ d ≤ i)) ∧
      ∀ b : Branch, ({i | b i = true} : Set ℕ).Finite →
        (U b).Finite ∧ (U b).ncard = Nat.nth (· ∈ S) ({i | b i = true} : Set ℕ).ncard := by
  classical
  let s := Nat.nth (· ∈ S)
  have strict : StrictMono s := Nat.nth_strictMono (p := (· ∈ S)) hS
  let k (b : Branch) := Nat.count (fun i => b i = true)
  choose pad inc size extra using pad_rule hp
  let F (b : Branch) : ℕ → Finset ℕ := Nat.rec (pad ∅ d (s 0)) fun i t =>
    if b i = true then pad (insert i t) (max d (i+1)) (s (k b i + 1)) else t
  have step (b : Branch) (i : ℕ) : F b (i+1) =
      if b i = true then pad (insert i (F b i)) (max d (i+1)) (s (k b i + 1))
      else F b i := rfl
  have card (b : Branch) (n : ℕ) : (F b n).card = s (k b n) := by
    induction n with
    | zero => exact size ∅ d (s 0) (by simp)
    | succ i ih =>
      rw [step, show k b (i+1) = k b i + if b i = true then 1 else 0 from Nat.count_succ _ _]
      split
      next h =>
        apply size
        exact (Finset.card_insert_le _ _).trans
          ((Nat.succ_le_succ ih.le).trans (strict (Nat.lt_succ_self _)))
      next => exact ih
  have depend (b c : Branch) (n : ℕ) (agree : ∀ i < n, b i = c i) : F b n = F c n := by
    induction n with
    | zero => rfl
    | succ i ih =>
      have eq : k b i = k c i := by
        unfold k
        rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
        apply congrArg Finset.card
        exact Finset.filter_congr fun j hj => by rw [agree j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))]
      rw [step, step, eq, agree i (Nat.lt_succ_self i), ih (fun _ h => agree _ (Nat.lt_succ_of_lt h))]
  have fixed (b : Branch) (i n : ℕ) (hi : i < n) : i ∈ F b n ↔ i ∈ F b (i+1) := by
    induction n, hi using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      rw [step]
      split
      next h =>
        refine Iff.trans ⟨?_, fun ht => inc _ _ _ (Finset.mem_insert_of_mem ht)⟩ ih
        intro ht
        have early := (extra _ _ _ i ht).resolve_right (fun late => by omega)
        exact (Finset.mem_insert.mp early).resolve_left (by omega)
      next => exact ih
  let U (b : Branch) := {i | i ∈ F b (i+1)}
  refine ⟨U, (continuous_code_iff U).mpr ?_, ?_, ?_, ?_⟩
  · intro i
    let V := {b : Branch | i ∈ U b}
    have eq : V = levelWord (i+1) ⁻¹' (levelWord (i+1) '' V) := by
      refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
      rintro x ⟨y, hy, same⟩
      change i ∈ F x (i+1)
      rw [← depend y x _ (levelWord_eq_iff.mp same)]
      exact hy
    rw [show {b : Branch | i ∈ U b} = _ from eq]
    exact (isClopen_discrete _).preimage (continuous_levelWord _)
  · intro b i hi
    change i ∈ F b (i+1)
    rw [step, ite_eq_left (show b i = true from hi)]
    exact inc _ _ _ (Finset.mem_insert_self _ _)
  · intro b i hi
    have valid (n : ℕ) (h : i ∈ F b n) : b i = true ∨ (i ∈ P ∧ d ≤ i) := by
      induction n with
      | zero => exact Or.inr ((extra ∅ d (s 0) i h).resolve_left (Finset.notMem_empty i))
      | succ j ih =>
        rw [step] at h
        split at h
        next hj =>
          rcases extra _ _ _ i h with old | late
          · rcases Finset.mem_insert.mp old with rfl | old
            · exact Or.inl hj
            · exact ih old
          · exact Or.inr ⟨late.1, (le_max_left _ _).trans late.2⟩
        next => exact ih h
    exact valid (i+1) hi
  · intro b finite
    obtain ⟨m, hm⟩ := finite.exists_le
    have stable (n : ℕ) (hn : m+1 ≤ n) : F b n = F b (m+1) := by
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ j hj ih => rw [step, ite_eq_right (fun h : b j = true => (hm j h).not_gt hj), ih]
    have eq : U b = (F b (m+1) : Set ℕ) := by
      ext i
      change i ∈ F b (i+1) ↔ i ∈ F b (m+1)
      rw [← fixed b i (max (m+1) (i+1)) (Nat.lt_succ_self i |>.trans_le (le_max_right _ _)),
        stable _ (le_max_left _ _)]
    have cnt : k b (m+1) = ({i | b i = true} : Set ℕ).ncard := by
      unfold k
      rw [Nat.count_eq_card_filter_range, ← Set.ncard_coe_finset]
      apply congrArg Set.ncard
      ext i
      exact ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨Finset.mem_range_succ_iff.mpr (hm i h), h⟩⟩
    rw [eq, Set.ncard_coe_finset]
    exact ⟨Finset.finite_toSet _, (card b (m+1)).trans (congrArg s cnt)⟩

/-- On all supports of size at most B the same continuous padding uses
only permitted sizes at most the Bth spectral value. -/
theorem exists_continuous_pad (hS : S.Infinite) (hp : P.Infinite) (d B : ℕ) :
    ∃ U : Branch → Set ℕ, Continuous (fun b => (U b).boolIndicator) ∧
      ∀ b : Branch, ({i | b i = true} : Set ℕ).Finite →
        ({i | b i = true} : Set ℕ).ncard ≤ B →
        {i | b i = true} ⊆ U b ∧ (U b).Finite ∧ (U b).ncard ∈ S ∧
          (U b).ncard ≤ Nat.nth (· ∈ S) B ∧ ∀ i ∈ U b, b i = true ∨ (i ∈ P ∧ d ≤ i) := by
  obtain ⟨U, cont, sub, extra, rank⟩ := exists_continuous_pad_exact hS hp d
  refine ⟨U, cont, fun b fin le => ?_⟩
  obtain ⟨finite, size⟩ := rank b fin
  refine ⟨sub b, finite, ?_, ?_, extra b⟩
  · rw [size]
    exact Nat.nth_mem_of_infinite (p := (· ∈ S)) hS _
  · rw [size]
    exact (Nat.nth_strictMono (p := (· ∈ S)) hS).monotone le

end InfiniteFamilies
