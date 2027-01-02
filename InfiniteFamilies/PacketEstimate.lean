import InfiniteFamilies.PacketCover

/-! A finite peeling estimate. Remove the least coordinate, a packet
covering its tail up to a small error, and the first packet met by the set.
The budget for all three terms at the next step is summably small. -/

namespace InfiniteFamilies.Coordinate
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Packets
variable {φ : SubmeasureCode} {K F : Set (Finset ℕ)} {A : Set ℕ} {x : ℕ → ℝ}

variable {p : ℕ → Finset ℕ}

def Ready (φ : SubmeasureCode) (K : Set (Finset ℕ)) (x : ℕ → ℝ)
    (p : ℕ → Finset ℕ) : Prop :=
  ∀ n i, (∃ k ≥ n, i ∈ p k) → ∀ t ∈ K, ∀ u ⊆ t, (∀ j ∈ u, i ≤ j) →
    φ.val u ≤ tolerance i → mass u x ≤ dropBudget n

theorem sparse_selection (ac : Controlled φ K x) (s : ℕ → Finset ℕ)
    (late : ∀ n, ∀ i ∈ s n, n ≤ i) :
    ∃ f : ℕ → ℕ, (∀ n, n ≤ f n) ∧ Ready φ K x (fun n => s (f n)) := by
  choose δ pos N h using fun n => ac.2 _ (drop_pos n)
  choose L b using fun n => tol_small (pos n)
  let f (k : ℕ) := max k ((range (k+1)).sup fun n => max (L n) (N n))
  refine ⟨f,fun _ => le_max_left _ _,?_⟩
  rintro n i ⟨k,hk,hi⟩ t ht u sub l a
  have bound : max (L n) (N n) ≤ i :=
    (le_sup (f := fun n => max (L n) (N n)) (mem_range.mpr (Nat.lt_succ_of_le hk))).trans
      ((le_max_right _ _).trans (late _ _ hi))
  exact h n t ht u sub (fun j hj => ((le_max_right _ _).trans bound).trans (l j hj))
    (a.trans ((tol_anti ((le_max_left _ _).trans bound)).trans (b n)))

theorem peel (empty : ∅ ∈ K) (mem : ∀ m, p m ∈ K) (ready : Ready φ K x p)
    (s : Finset ℕ) (hs : s ∈ cover φ K) (n : ℕ)
    (hit : ∀ i ∈ s, ∃ k ≥ n, i ∈ p k)
    (C : ℝ) (pos : 0 ≤ C) (bd : ∀ t ∈ K, ∀ u ⊆ s, u ⊆ t → mass u x ≤ C) :
    mass s x ≤ 3*C + 3*tolerance n := by
  induction s using Finset.strongInductionOn generalizing n C with
  | _ s ih =>
    by_cases ne : s.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp ne,mass,sum_empty]
      have := tol_pos n
      positivity
    let i := s.min' ne
    have hi : i ∈ s := min'_mem _ _
    have first (j) (hj : j ∈ s) : i ≤ j := min'_le _ _ hj
    obtain ⟨k,hk,memi⟩ := hit i hi
    have ex : ∃ m, n ≤ m ∧ ∃ j ∈ s, j ∈ p m := ⟨k,hk,i,hi,memi⟩
    let m := Nat.find ex
    obtain ⟨nm,a,ha,am⟩ := Nat.find_spec ex
    obtain ⟨t,ht,small⟩ := hs i hi
    let d := s \ {i}
    let e := d \ t
    let r := e \ p m
    have ds : d ⊆ s := sdiff_subset
    have es : e ⊆ s := sdiff_subset.trans ds
    have rs : r ⊆ s := sdiff_subset.trans es
    have strict : r ⊂ s := by
      refine ⟨rs,fun h => ?_⟩
      have ir : i ∈ r := h hi
      have id' : i ∈ d := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ir).1).1
      exact (mem_sdiff.mp id').2 (mem_singleton_self _)
    have rest : r ⊆ remainder s i t := by
      intro j hj
      have he : j ∈ e := (mem_sdiff.mp hj).1
      obtain ⟨hd,nt⟩ := mem_sdiff.mp he
      obtain ⟨sj,ni⟩ := mem_sdiff.mp hd
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨sj,lt_of_le_of_ne (first j sj)
        (Ne.symm (mt mem_singleton.mpr ni))⟩,nt⟩
    have future (j) (hj : j ∈ s) : ∃ l ≥ m, j ∈ p l := by
      obtain ⟨l,nl,hl⟩ := hit j hj
      exact ⟨l,Nat.find_min' ex ⟨nl,j,hj,hl⟩,hl⟩
    have next (j) (hj : j ∈ r) : ∃ l ≥ m+1, j ∈ p l := by
      obtain ⟨l,ml,hl⟩ := future j (rs hj)
      have ne : m ≠ l := fun eq => (mem_sdiff.mp hj).2 (eq.symm ▸ hl)
      exact ⟨l,lt_of_le_of_ne ml ne,hl⟩
    have tail := ih r strict ((cover_full φ empty).2 _ hs _ rs) (m+1) next
      (dropBudget m) (drop_pos _).le (fun v hv u ur uv =>
        ready m i (future i hi) v hv u uv (fun j hj => first _ (rs (ur hj)))
          ((φ.mono (ur.trans rest)).trans small.le))
    have c₁ := bd _ (mem k) (s ∩ {i}) inter_subset_left
      (inter_subset_right.trans (singleton_subset_iff.mpr memi))
    have c₂ := bd _ ht (d ∩ t) (inter_subset_left.trans ds) inter_subset_right
    have c₃ := bd _ (mem m) (e ∩ p m) (inter_subset_left.trans es) inter_subset_right
    have budget : dropBudget m + tolerance (m+1) ≤ tolerance n := by
      apply le_trans _ (tol_anti nm)
      unfold tolerance dropBudget
      push_cast
      rw [show (m:ℝ)+1+1 = m+2 by ring]
      linarith
    have a₁ : mass d x + mass (s ∩ {i}) x = mass s x := mass_split _ _ _
    have a₂ : mass e x + mass (d ∩ t) x = mass d x := mass_split _ _ _
    have a₃ : mass r x + mass (e ∩ p m) x = mass e x := mass_split _ _ _
    linarith

end Packets
end
end InfiniteFamilies.Coordinate
