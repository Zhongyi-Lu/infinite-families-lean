import InfiniteFamilies.Positive
import Mathlib.Data.Nat.Find

/-! Uniform bounds on the width of positive covers after finitely many label deletions. -/

namespace InfiniteFamilies

/-- Every deletion of at most `r` labels permits a cover of width at most `k`.
The cover itself may depend on the deleted labels. -/
def RobustWidth (F : Branch → Set ℕ) (U : Set Branch) (r k : ℕ) : Prop :=
  ∀ D : Finset ℕ, D.card ≤ r → PositiveCover F U D k

variable {F : Branch → Set ℕ} {U : Set Branch}

private theorem weaken_cover {D E : Finset ℕ} {k l : ℕ}
    (h : PositiveCover F U E k) (hDE : D ⊆ E) (hkl : k ≤ l) :
    PositiveCover F U D l := by
  obtain ⟨C, hC, hU⟩ := h
  exact ⟨C, fun t ht => ⟨(hC t ht).1.trans hkl, (hC t ht).2.mono_right hDE⟩, hU⟩

/-- A cover for each finite deletion gives a uniform width bound for each budget.
At the induction step, reserve the entire support of one cover for later stages.
A deletion hitting that support uses up one unit of the remaining budget. -/
theorem exists_robustWidth (h : ∀ D : Finset ℕ, ∃ k : ℕ, PositiveCover F U D k) (r : ℕ) :
    ∃ k, RobustWidth F U r k := by
  suffices aux : ∀ E : Finset ℕ, ∃ k, ∀ D : Finset ℕ, D.card ≤ r →
      PositiveCover F U (E ∪ D) k by
    simpa only [Finset.empty_union, RobustWidth] using aux ∅
  induction r with
  | zero =>
    intro E
    obtain ⟨k, hk⟩ := h E
    refine ⟨k, fun D hD => ?_⟩
    rwa [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hD), Finset.union_empty]
  | succ r ih =>
    intro E
    obtain ⟨w, C, hC, hU⟩ := h E
    let S := C.biUnion id
    obtain ⟨k, hk⟩ := ih (E ∪ S)
    refine ⟨max w k, fun D hD => ?_⟩
    by_cases hSD : Disjoint S D
    · refine ⟨C, fun t ht => ⟨(hC t ht).1.trans (le_max_left _ _), ?_⟩, hU⟩
      exact Finset.disjoint_union_right.mpr
        ⟨(hC t ht).2, hSD.mono_left (Finset.subset_biUnion_of_mem id ht)⟩
    · obtain ⟨i, hiS, hiD⟩ := Finset.not_disjoint_iff.mp hSD
      have hcard := Nat.le_of_lt_succ ((Finset.card_erase_lt_of_mem hiD).trans_le hD)
      apply weaken_cover (hk (D.erase i) hcard) _ (le_max_right w k)
      simp only [Finset.subset_iff, Finset.mem_union, Finset.mem_erase]
      grind

/-- For a nontrivial target the least possible uniform width is positive.
Writing it as `g r + 1` gives a monotone profile with a strict threshold. -/
theorem exists_width_profile (h : ∀ D : Finset ℕ, ∃ k : ℕ, PositiveCover F U D k)
    (hne : U.Nonempty) (hproper : U ≠ Set.univ) :
    ∃ g : ℕ → ℕ, Monotone g ∧ ∀ r k, RobustWidth F U r k ↔ g r < k := by
  classical
  have hex := exists_robustWidth h
  refine ⟨fun r => Nat.find (hex r) - 1, ?_, ?_⟩
  · intro r s hrs
    apply Nat.sub_le_sub_right
    exact Nat.find_mono fun _ hw D hD => hw D (hD.trans hrs)
  · intro r k
    have hp : 0 < Nat.find (hex r) := by
      apply (Nat.find_pos _).mpr
      intro hw
      obtain ⟨C, hC, hU⟩ := hw ∅ (by simp)
      obtain ⟨x, hx⟩ := hne
      obtain ⟨t, ht, _⟩ := (hU x).mp hx
      have he : t = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hC t ht).1)
      subst t
      exact hproper (Set.eq_univ_of_forall fun y => (hU y).mpr ⟨∅, ht, by simp⟩)
    rw [← Nat.succ_le_iff, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
    exact ⟨Nat.find_min' (hex r), fun hle D hD =>
      weaken_cover (Nat.find_spec (hex r) D hD) (Finset.Subset.refl D) hle⟩

end InfiniteFamilies
