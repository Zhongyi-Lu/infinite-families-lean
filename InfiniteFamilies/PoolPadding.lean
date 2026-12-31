import InfiniteFamilies.Coordinates

/-!
Extend every external trace by m fresh labels in one finite interval on the
eventual plateau of the width profile. Choices depend only on that interval,
so all membership tests stay clopen.
-/

namespace InfiniteFamilies

/-- A uniform trace-size bound allows m labels to be added using a pool of
N + m labels, at or above any prescribed threshold L. -/
theorem exists_pool_padding (T : Branch → Set ℕ) (ht : ClopenTests T)
    (hf : ∀ b, (T b).Finite) (m N L : ℕ) (hb : ∀ b, (T b).ncard ≤ N) :
    ∃ (P : Branch → Set ℕ) (B : Finset ℕ), ClopenTests P ∧ (∀ b, (P b).Finite) ∧
      (∀ b, (P b).ncard = m + (T b).ncard) ∧ (∀ b, T b ⊆ P b) ∧
      (∀ b, P b ⊆ T b ∪ ↑B) ∧ (∀ i ∈ B, L ≤ i) := by
  let B := Finset.Ico L (L + (N + m))
  have hB : (B : Set ℕ).ncard = N + m := by
    rw [Set.ncard_coe_finset, Nat.card_Ico, Nat.add_sub_cancel_left]
  -- Branches with the same available labels share a single choice.
  choose pick sub fin card using fun s : Set ℕ =>
    Set.exists_subset_ncard_eq (min_le_right m s.ncard)
  let A (b : Branch) := pick ((B : Set ℕ) \ T b)
  have ha (b : Branch) : (A b).ncard = m := by
    have h := Set.le_ncard_sdiff (T b) (B : Set ℕ) (hf b)
    rw [hB] at h
    have := hb b
    unfold A
    rw [card, min_eq_left (by omega)]
  have hc : ClopenTests A := by
    let mask (b : Branch) (i : B) := code T b i.val
    have cont : Continuous mask := continuous_pi fun i =>
      (continuous_apply i.val).comp ((continuous_code_iff T).mpr ht)
    intro i
    let V : Set Branch := {b | i ∈ A b}
    have eq : V = mask ⁻¹' (mask '' V) := by
      refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
      rintro x ⟨y, hy, same⟩
      have he : (B : Set ℕ) \ T y = (B : Set ℕ) \ T x := by
        ext j
        refine and_congr_right fun hj => not_congr ?_
        rw [← code_true_iff, ← code_true_iff]
        exact iff_of_eq (congrArg (· = true) (congrFun same ⟨j, hj⟩))
      change i ∈ pick ((B : Set ℕ) \ T x)
      rw [← he]
      exact hy
    change IsClopen V
    rw [eq]
    exact (isClopen_discrete _).preimage cont
  refine ⟨fun b => A b ∪ T b, B, fun i => (hc i).union (ht i),
    fun b => (fin _).union (hf b), ?_, fun _ => Set.subset_union_right, ?_,
    fun _ hi => (Finset.mem_Ico.mp hi).1⟩
  · intro b
    have dis : Disjoint (A b) (T b) := Set.disjoint_sdiff_left.mono_left (sub _)
    rw [Set.ncard_union_eq dis (fin _) (hf b), ha]
  · intro b i hi
    exact hi.elim (fun h => Or.inr ((sub _ h).1)) Or.inl

end InfiniteFamilies
