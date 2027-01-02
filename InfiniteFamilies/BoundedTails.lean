import InfiniteFamilies.ColumnMatrix

/-! Bounded tests imply vanishing tails exactly on the coordinate
subspaces containing no copy of c₀. All quantifiers are relative to A. -/

namespace InfiniteFamilies.Coordinate
open Finset
open scoped Classical
noncomputable section
variable {F : Set (Finset ℕ)} {A : Set ℕ}

def Tight (F : Set (Finset ℕ)) (A : Set ℕ) : Prop :=
  ∀ x : ℕ → ℝ, ∀ b : ℝ, (∀ t ∈ F, (t : Set ℕ) ⊆ A → mass t x ≤ b) →
    ∀ ε : ℝ, 0 < ε → ∃ d : Finset ℕ, ∀ t ∈ F, (t : Set ℕ) ⊆ A →
      Disjoint t d → mass t x ≤ ε

theorem Tight.exclude (ht : Tight F A) (hf : FullCover F) : ¬ ContainsC0 F A := by
  intro copy
  obtain ⟨M⟩ := TestMatrix.of_copy hf copy
  let a : ℕ → ℝ := fun _ => 1
  have bd := M.upper (show SupLE a 1 from fun _ => by simp [a])
  obtain ⟨d,le⟩ := ht _ _ (fun s hs _ => bd s hs) 1 one_pos
  let i := d.sup id + 1
  have dis : Disjoint (M.s i) d := disjoint_left.mpr fun x hx h =>
    (Nat.not_succ_le_self _) ((M.escape i x hx).trans (le_sup (f := id) h))
  have ub := le _ (M.face i) (M.sub i) dis
  have e := M.part a (M.s i) i
  rw [inter_self,show a i = 1 from rfl,abs_one,one_div] at e
  rw [e,inv_mul_le_iff₀ M.low,mul_one] at ub
  exact (M.big i).not_ge ub

theorem tight_of_exclude (hf : FullCover F) (no : ¬ ContainsC0 F A) : Tight F A := by
  intro x b bd ε pos
  by_contra! bad
  choose next good using bad
  let s (n : ℕ) : Finset ℕ := Nat.rec (next ∅) (fun _ u => next (range (u.sup id + 1))) n
  have ok (n : ℕ) : s n ∈ F ∧ (∀ ⦃x⦄, x ∈ s n → x ∈ A) ∧ ε < mass (s n) x := by
    cases n with
    | zero => exact ⟨(good ∅).1,(good ∅).2.1,(good ∅).2.2.2⟩
    | succ i =>
      have h := good (range ((s i).sup id + 1))
      exact ⟨h.1,h.2.1,h.2.2.2⟩
  have ne (n) : (s n).Nonempty := by
    by_contra! emp
    have h := (ok n).2.2
    simp [emp,mass] at h
    exact (not_lt_of_ge pos.le) h
  have step (i) : ∀ a ∈ s i, ∀ c ∈ s (i+1), a < c := by
    intro a ha c hc
    by_contra! h
    have le := le_sup (f := id) ha
    exact disjoint_left.mp (good (range ((s i).sup id + 1))).2.2.1 hc
      (mem_range.mpr (Nat.lt_succ_of_le (h.trans le)))
  have late (i j) (lt : i < j) : ∀ a ∈ s i, ∀ c ∈ s j, a < c := by
    induction j,lt using Nat.le_induction with
    | base => exact step i
    | succ j _ ih =>
      obtain ⟨y,hy⟩ := ne j
      exact fun a ha c hc => (ih a ha y hy).trans (step j y hy c hc)
  apply no
  apply (matrix_iff hf _).mpr
  have p := pos.trans_le ((ok 0).2.2.le.trans (bd _ (ok 0).1 (ok 0).2.1))
  refine ⟨s,fun _ => x,b,ε,p,pos,fun n => (ok n).1,fun n => (ok n).2.1,
    fun n => (ok n).2.2,late,?_⟩
  intro t ht n
  let f := fun j => t ∩ s j
  have dis : Set.PairwiseDisjoint (↑(range n) : Set ℕ) f := by
    intro i _ j _ neq
    refine disjoint_left.mpr fun a ha hb => ?_
    have u := (mem_inter.mp ha).2
    have v := (mem_inter.mp hb).2
    rcases lt_or_gt_of_ne neq with h | h
    · exact (late i j h a u a v).false
    · exact (late j i h a v a u).false
  change ∑ j ∈ range n, mass (f j) x ≤ b
  unfold mass
  rw [← sum_biUnion dis]
  apply bd
  · exact hf.2 _ ht _ (fun a ha => by
      obtain ⟨j,_,h⟩ := mem_biUnion.mp ha
      exact (mem_inter.mp h).1)
  · intro a ha
    obtain ⟨j,_,h⟩ := mem_biUnion.mp ha
    exact (ok j).2.1 (mem_inter.mp h).2

theorem tight_iff (hf : FullCover F) (A : Set ℕ) : Tight F A ↔ ¬ ContainsC0 F A :=
  ⟨fun h => h.exclude hf,tight_of_exclude hf⟩

end
end InfiniteFamilies.Coordinate
