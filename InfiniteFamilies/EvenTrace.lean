import InfiniteFamilies.Trace
import InfiniteFamilies.Hereditary
import Mathlib.Algebra.Group.Even
import Mathlib.Data.Set.Card

/-!
Use adjacent two-element blocks. The first input bit chooses the offset of the
partition. The remaining bits select the blocks subject to their capacities.
-/

namespace InfiniteFamilies

/-- Replace each index by the pair starting at `p + 2 * j`. -/
def pairedTrace (p : ℕ) (S : Set ℕ) : Set ℕ :=
  {i | ∃ j ∈ S, i = p + 2 * j ∨ i = p + 2 * j + 1}

private theorem paired_finite_even (p : ℕ) {S : Set ℕ} (hs : S.Finite) :
    (pairedTrace p S).Finite ∧ Even (pairedTrace p S).ncard := by
  let f (j : ℕ) := p + 2 * j
  let h (j : ℕ) := p + 2 * j + 1
  have eq : pairedTrace p S = (f '' S) ∪ (h '' S) := by
    ext i
    constructor
    · rintro ⟨j, hj, rfl | rfl⟩
      · exact Or.inl ⟨j, hj, rfl⟩
      · exact Or.inr ⟨j, hj, rfl⟩
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact ⟨j, hj, Or.inl rfl⟩
      · exact ⟨j, hj, Or.inr rfl⟩
  have hf : Function.Injective f := by unfold Function.Injective f; intros; omega
  have hh : Function.Injective h := by unfold Function.Injective h; intros; omega
  have disj : Disjoint (f '' S) (h '' S) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, _, rfl⟩ ⟨j, _, e⟩
    unfold h f at e
    omega
  rw [eq, Set.ncard_union_eq disj (hs.image f) (hs.image h),
    Set.ncard_image_of_injective _ hf, Set.ncard_image_of_injective _ hh]
  exact ⟨(hs.image f).union (hs.image h), S.ncard, rfl⟩

private theorem paired_mem (p i : ℕ) (S : Set ℕ) :
    i ∈ pairedTrace p S ↔ p ≤ i ∧ (i - p) / 2 ∈ S := by
  constructor
  · rintro ⟨j, hj, he⟩
    have eq : (i - p) / 2 = j := by omega
    exact ⟨by omega, eq.symm ▸ hj⟩
  · rintro ⟨hi, hj⟩
    exact ⟨_, hj, by omega⟩

/-- Every allowed finite set of blocks occurs for either offset, with clopen tests.
No monotonicity of the capacity function is needed for this parametrization. -/
theorem exists_evenTrace (g : ℕ → ℕ) :
    ∃ T : Branch → Set ℕ, (∀ i, IsClopen {b | i ∈ T b}) ∧ (∀ b, (T b).Finite) ∧
      (∀ b, Even (T b).ncard) ∧ ∅ ∈ Set.range T ∧
      ∀ s : Set ℕ, s ∈ Set.range T ↔ ∃ p : ℕ, p ≤ 1 ∧
        ∃ S ∈ capacityFamily (fun j => g (p + 2 * j)), s = pairedTrace p S := by
  let cap (p j : ℕ) := g (p + 2 * j)
  have select (p : ℕ) : ∃ B : Branch → Set ℕ,
      (∀ i, IsClopen {b | i ∈ B b}) ∧ Set.range B = capacityFamily (cap p) := by
    obtain ⟨he, _, hd, hc⟩ := capacityFamily_properties (cap p)
    exact parametrize_hereditary he hd hc
  choose B htest hrange using select
  let tail (b : Branch) : Branch := fun i => b (i + 1)
  let P (p : ℕ) (b : Branch) := pairedTrace p (B p (tail b))
  let T (b : Branch) := if b 0 = true then P 1 b else P 0 b
  have hc (p i : ℕ) : IsClopen {b | i ∈ P p b} := by
    by_cases hi : p ≤ i
    · have eq : {b | i ∈ P p b} = tail ⁻¹' {b | (i - p) / 2 ∈ B p b} := by
        ext b
        exact (paired_mem p i _).trans (and_iff_right hi)
      rw [eq]
      exact (htest p _).preimage (continuous_pi fun j => continuous_apply (j + 1))
    · have eq : {b | i ∈ P p b} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun b hb => hi ((paired_mem p i _).mp hb).1
      rw [eq]
      exact isClopen_empty
  have range_T (s : Set ℕ) : s ∈ Set.range T ↔ ∃ p : ℕ, p ≤ 1 ∧
      ∃ S ∈ capacityFamily (cap p), s = pairedTrace p S := by
    constructor
    · rintro ⟨b, rfl⟩
      have mem (p : ℕ) : B p (tail b) ∈ capacityFamily (cap p) := by
        rw [← hrange p]
        exact Set.mem_range_self _
      unfold T
      split
      · exact ⟨1, le_rfl, _, mem 1, rfl⟩
      · exact ⟨0, Nat.zero_le _, _, mem 0, rfl⟩
    · rintro ⟨p, hp, S, hs, rfl⟩
      rw [← hrange p] at hs
      obtain ⟨b, rfl⟩ := hs
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with rfl | rfl
      · exact ⟨fun n => Nat.casesOn n false b, rfl⟩
      · exact ⟨fun n => Nat.casesOn n true b, rfl⟩
  have good (b : Branch) : (T b).Finite ∧ Even (T b).ncard := by
    obtain ⟨p, _, S, hs, heq⟩ := (range_T _).mp (Set.mem_range_self b)
    rw [heq]
    exact paired_finite_even p ((capacityFamily_properties (cap p)).2.1 S hs)
  refine ⟨T, fun i => ?_, fun b => (good b).1, fun b => (good b).2, ?_, range_T⟩
  · let A : Set Branch := {b | b 0 = true}
    have ha : IsClopen A := (isClopen_discrete {true}).preimage (continuous_apply 0)
    have eq : {b | i ∈ T b} = (A ∩ {b | i ∈ P 1 b}) ∪ (Aᶜ ∩ {b | i ∈ P 0 b}) := by
      ext b
      by_cases h : b 0 = true <;> simp [A, T, h]
    rw [eq]
    exact (ha.inter (hc 1 i)).union (ha.compl.inter (hc 0 i))
  · exact (range_T _).mpr ⟨0, Nat.zero_le _, ∅, (capacityFamily_properties (cap 0)).1,
      by simp [pairedTrace]⟩

end InfiniteFamilies
