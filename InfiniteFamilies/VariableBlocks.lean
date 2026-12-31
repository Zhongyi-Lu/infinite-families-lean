import InfiniteFamilies.Trace
import InfiniteFamilies.Coordinates
import InfiniteFamilies.Hereditary

/-!
Turn any finite test admitted by the capacity constraint into a union of
successive intervals. Their lengths are the gaps in the prescribed spectrum.
The decision to open a block at n reads only the input at positions ≤ n.
-/

namespace InfiniteFamilies

open scoped Classical

private def gapBlock (s : ℕ → ℕ) (r n : ℕ) : Finset ℕ :=
  Finset.Ico n (n + (s (r+1) - s r))

/-- The two components record the chosen starting positions and their coverage. -/
private noncomputable def scan (s : ℕ → ℕ) (A : Set ℕ) : ℕ → Finset ℕ × Finset ℕ
  | 0 => (∅, ∅)
  | n + 1 =>
    let q := scan s A n
    if n ∈ A ∧ n ∉ q.2 then (insert n q.1, q.2 ∪ gapBlock s q.1.card n) else q

private noncomputable def expandBlocks (s : ℕ → ℕ) (A : Set ℕ) : Set ℕ :=
  {i | i ∈ (scan s A (i+1)).2}

variable {s g : ℕ → ℕ} {A : Set ℕ}

private theorem scan_agree {B : Set ℕ} {n : ℕ} (h : ∀ i < n, i ∈ A ↔ i ∈ B) :
    scan s A n = scan s B n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan, scan, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem tests_expandBlocks {U : Branch → Set ℕ} (hu : ClopenTests U) (s : ℕ → ℕ) :
    ClopenTests (fun b => expandBlocks s (U b)) := by
  intro i
  let f (b : Branch) (j : Fin (i+1)) := code U b j.val
  have hf : Continuous f := continuous_pi fun j =>
    (continuous_apply j.val).comp ((continuous_code_iff U).mpr hu)
  let V : Set Branch := {b | i ∈ expandBlocks s (U b)}
  have eq : V = f ⁻¹' (f '' V) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
    rintro b ⟨c, hc, h⟩
    have agree : scan s (U c) (i+1) = scan s (U b) (i+1) := by
      apply scan_agree
      intro j hj
      rw [← code_true_iff, ← code_true_iff]
      exact iff_of_eq (congrArg (· = true) (congrFun h ⟨j, hj⟩))
    change i ∈ (scan s (U b) (i+1)).2
    rw [← agree]
    exact hc
  change IsClopen V
  rw [eq]
  exact (isClopen_discrete _).preimage hf

private theorem subset_expandBlocks (hs : StrictMono s) (A : Set ℕ) :
    A ⊆ expandBlocks s A := by
  intro i hi
  change i ∈ (scan s A (i+1)).2
  simp only [scan]
  split
  · have h := hs (show (scan s A i).1.card < (scan s A i).1.card + 1 by omega)
    exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
  · rename_i h
    exact Classical.byContradiction (fun he => h ⟨hi, he⟩)

private theorem scan_stable {i n m : ℕ} (hi : i < n) (hm : n ≤ m) :
    i ∈ (scan s A m).2 ↔ i ∈ (scan s A n).2 := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    simp only [scan]
    split
    · simp only [Finset.mem_union, gapBlock, Finset.mem_Ico, not_le.mpr (hi.trans_le hm),
        false_and, or_false]
      exact ih
    · exact ih

private theorem expandBlocks_finite_scan (s : ℕ → ℕ) (hf : A.Finite) :
    ∃ n, expandBlocks s A = ((scan s A n).2 : Set ℕ) := by
  obtain ⟨m, hm⟩ := hf.exists_le
  have done (k : ℕ) (hk : m+1 ≤ k) : scan s A k = scan s A (m+1) := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have h : k ∉ A := fun h => (Nat.not_lt_of_le (hm k h)) hk
      simp only [scan, h, false_and, ite_false, ih]
  refine ⟨m+1, ?_⟩
  ext i
  change i ∈ (scan s A (i+1)).2 ↔ i ∈ (scan s A (m+1)).2
  rcases le_total (m+1) (i+1) with h | h
  · rw [done _ h]
  · exact (scan_stable (Nat.lt_succ_self i) h).symm

private def Spaced (d : ℕ) (u : Finset ℕ) : Prop :=
  ∀ j ∈ u, ∀ l ∈ u, j < l → j + d ≤ l

private theorem Spaced.restrict {d e : ℕ} {u v : Finset ℕ}
    (h : Spaced d u) (hle : e ≤ d) (hsub : v ⊆ u) : Spaced e v :=
  fun j hj _ hl hjl => (Nat.add_le_add_left hle j).trans (h _ (hsub hj) _ (hsub hl) hjl)

private theorem one_in_gapBlock {r n : ℕ} {u : Finset ℕ}
    (sub : u ⊆ gapBlock s r n) (h : Spaced (s (r+1)) u) : u.card ≤ 1 := by
  by_contra hc
  have neq : ∃ a ∈ u, ∃ b ∈ u, a ≠ b := by
    by_contra! he
    exact hc (Finset.card_le_one.mpr he)
  obtain ⟨a, ha, b, hb, ne⟩ := neq
  have h1 := Finset.mem_Ico.mp (sub ha)
  have h2 := Finset.mem_Ico.mp (sub hb)
  rcases lt_or_gt_of_ne ne with hab | hba
  · have := h _ ha _ hb hab
    omega
  · have := h _ hb _ ha hba
    omega

/-- Past the current input position, coverage consists only of a possible
tail of the last block. So an uncovered position can start a disjoint block. -/
private structure Valid (s : ℕ → ℕ) (A : Set ℕ) (n : ℕ) (p : Finset ℕ × Finset ℕ) : Prop where
  starts : (p.1 : Set ℕ) ⊆ A
  before : ∀ i ∈ p.1, i < n
  support : ∀ i ∈ p.2, ∃ j ∈ p.1, j ≤ i
  tail : ∀ i j, n ≤ i → i ≤ j → j ∈ p.2 → i ∈ p.2
  size : p.2.card = s p.1.card
  sparse : ∀ u : Finset ℕ, u ⊆ p.2 → Spaced (s p.1.card) u → u.card ≤ p.1.card

private theorem Valid.skip {n : ℕ} {p : Finset ℕ × Finset ℕ} (h : Valid s A n p) :
    Valid s A (n+1) p :=
  { h with
    before := fun i hi => Nat.lt_succ_of_lt (h.before i hi)
    tail := fun i j hi => h.tail i j (Nat.le_of_succ_le hi) }

private theorem Valid.add {n : ℕ} {p : Finset ℕ × Finset ℕ}
    (h : Valid s A n p) (hs : StrictMono s) (ha : n ∈ A) (hb : n ∉ p.2) :
    Valid s A (n+1) (insert n p.1, p.2 ∪ gapBlock s p.1.card n) := by
  have fresh : n ∉ p.1 := fun hn => Nat.lt_irrefl _ (h.before n hn)
  have dis : Disjoint p.2 (gapBlock s p.1.card n) := by
    apply Finset.disjoint_left.mpr
    intro i hi hn
    exact hb (h.tail n i le_rfl (Finset.mem_Ico.mp hn).1 hi)
  have le : s p.1.card ≤ s (p.1.card + 1) := hs.monotone (Nat.le_succ _)
  constructor
  · simpa only [Finset.coe_insert] using Set.insert_subset ha h.starts
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (h.before _ hi)
  · intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · obtain ⟨j, hj, he⟩ := h.support _ hi
      exact ⟨j, Finset.mem_insert_of_mem hj, he⟩
    · exact ⟨n, Finset.mem_insert_self _ _, (Finset.mem_Ico.mp hi).1⟩
  · intro i j hi hij hj
    rcases Finset.mem_union.mp hj with hj | hj
    · exact Finset.mem_union_left _ (h.tail _ _ (Nat.le_of_succ_le hi) hij hj)
    · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr
        ⟨Nat.le_of_succ_le hi, hij.trans_lt (Finset.mem_Ico.mp hj).2⟩)
  · change (p.2 ∪ gapBlock s p.1.card n).card = s (insert n p.1).card
    rw [Finset.card_union_of_disjoint dis, h.size, gapBlock, Nat.card_Ico,
      Finset.card_insert_of_notMem fresh]
    omega
  · intro u hu hsep
    simp only [Finset.card_insert_of_notMem fresh] at hsep ⊢
    have c1 := h.sparse (u ∩ p.2) Finset.inter_subset_right
      (hsep.restrict le Finset.inter_subset_left)
    have sub : u \ p.2 ⊆ gapBlock s p.1.card n := fun _ hi =>
      (Finset.mem_union.mp (hu (Finset.mem_sdiff.mp hi).1)).resolve_left
        (Finset.mem_sdiff.mp hi).2
    have c2 := one_in_gapBlock sub (hsep.restrict le_rfl Finset.sdiff_subset)
    exact (Finset.card_inter_add_card_sdiff u p.2) ▸ Nat.add_le_add c1 c2

private theorem scan_valid (hs : StrictMono s) (h0 : s 0 = 0) (A : Set ℕ) (n : ℕ) :
    Valid s A n (scan s A n) := by
  induction n with
  | zero =>
    constructor
    · simp [scan]
    · simp [scan]
    · simp [scan]
    · simp [scan]
    · simp [scan, h0]
    · simp [scan]
  | succ n ih =>
    simp only [scan]
    split
    · rename_i h
      exact ih.add hs h.1 h.2
    · exact ih.skip

private theorem expandBlocks_spec (hs : StrictMono s) (h0 : s 0 = 0) (hg : Monotone g)
    (ha : A ∈ capacityFamily g) :
    (expandBlocks s A).Finite ∧
    (∃ j, (expandBlocks s A).ncard = s j ∧ ∀ i ∈ expandBlocks s A, j ≤ g i) ∧
    ∀ i ∈ expandBlocks s A, ∀ u : Finset ℕ, (u : Set ℕ) ⊆ expandBlocks s A →
      Spaced (s (g i)) u → u.card ≤ g i := by
  obtain ⟨n, hn⟩ := expandBlocks_finite_scan s ((capacityFamily_properties g).2.1 A ha)
  rw [hn]
  let p := scan s A n
  have h : Valid s A n p := scan_valid hs h0 A n
  have bound (i : ℕ) (hi : i ∈ p.2) : p.1.card ≤ g i := by
    obtain ⟨j, hj, hji⟩ := h.support i hi
    exact (ha p.1 h.starts j hj).trans (hg hji)
  refine ⟨Finset.finite_toSet _, ⟨p.1.card, ?_, bound⟩, ?_⟩
  · rw [Set.ncard_coe_finset]
    exact h.size
  · intro i hi u hu hsep
    have le := bound i hi
    exact (h.sparse u hu (hsep.restrict (hs.monotone le) (Finset.Subset.refl u))).trans le

/-- A continuous family of finite traces with prescribed sizes. A capacity
test fits in some trace, but a test of widely spaced points in a trace
can have at most as many points as the capacity at any one of its labels. -/
theorem exists_variable_blocks (s g : ℕ → ℕ) (hs : StrictMono s) (h0 : s 0 = 0)
    (hg : Monotone g) :
    ∃ T : Branch → Set ℕ, ClopenTests T ∧ (∀ b, (T b).Finite) ∧
      (∀ b, ∃ j, (T b).ncard = s j ∧ ∀ i ∈ T b, j ≤ g i) ∧
      (∀ t : Finset ℕ, (∀ i ∈ t, t.card ≤ g i) → ∃ b, (t : Set ℕ) ⊆ T b) ∧
      (∀ b i, i ∈ T b → ∀ u : Finset ℕ, (u : Set ℕ) ⊆ T b →
        (∀ j ∈ u, ∀ l ∈ u, j < l → j + s (g i) ≤ l) → u.card ≤ g i) := by
  obtain ⟨he, _, hd, hc⟩ := capacityFamily_properties g
  obtain ⟨U, hu, hr⟩ := parametrize_hereditary he hd hc
  have mem (b : Branch) : U b ∈ capacityFamily g := hr ▸ Set.mem_range_self b
  have good (b : Branch) := expandBlocks_spec hs h0 hg (mem b)
  refine ⟨fun b => expandBlocks s (U b), tests_expandBlocks hu s,
    fun b => (good b).1, fun b => (good b).2.1, ?_, fun b => (good b).2.2⟩
  intro t ht
  have h := (capacityFamily_finset g t).mpr ht
  rw [← hr] at h
  obtain ⟨b, hb⟩ := h
  exact ⟨b, hb ▸ subset_expandBlocks hs (U b)⟩

end InfiniteFamilies
