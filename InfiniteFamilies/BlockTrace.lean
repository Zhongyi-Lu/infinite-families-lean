import InfiniteFamilies.Trace
import InfiniteFamilies.Hereditary
import Mathlib.Data.Set.Card

/-! Continuous families of finite traces made of consecutive blocks of length d. -/

namespace InfiniteFamilies

/-- The union of the blocks starting at `p + d * j` for `j ∈ S`. -/
def blockTrace (d p : ℕ) (S : Set ℕ) : Set ℕ := {i | p ≤ i ∧ (i - p) / d ∈ S}

private theorem blockTrace_card {d : ℕ} (hd : 0 < d) (p : ℕ) {S : Set ℕ} (hs : S.Finite) :
    (blockTrace d p S).Finite ∧ (blockTrace d p S).ncard = d * S.ncard := by
  let f (z : Fin d × ℕ) := p + (z.1.val + d * z.2)
  have index (z : Fin d × ℕ) : (f z - p) / d = z.2 := by
    unfold f
    rw [Nat.add_sub_cancel_left, Nat.add_mul_div_left _ _ hd,
      Nat.div_eq_of_lt z.1.isLt, Nat.zero_add]
  have inj : Function.Injective f := by
    intro z w he
    have he' : z.2 = w.2 := by rw [← index z, he, index]
    apply Prod.ext _ he'
    apply Fin.ext
    unfold f at he
    rw [he'] at he
    exact Nat.add_right_cancel (Nat.add_left_cancel he)
  have eq : blockTrace d p S = f '' (Set.univ ×ˢ S) := by
    ext i
    constructor
    · rintro ⟨h, hi⟩
      refine ⟨(⟨_, Nat.mod_lt (i - p) hd⟩, (i - p) / d), ⟨Set.mem_univ _, hi⟩, ?_⟩
      exact (congrArg (p + ·) (Nat.mod_add_div (i - p) d)).trans (Nat.add_sub_of_le h)
    · rintro ⟨z, hz, rfl⟩
      exact ⟨Nat.le_add_right _ _, (index z).symm ▸ hz.2⟩
  rw [eq, Set.ncard_image_of_injective _ inj, Set.ncard_prod, Set.ncard_univ, Nat.card_fin]
  exact ⟨(Set.finite_univ.prod hs).image f, rfl⟩

/-- One initial bit selects either the last offset or the union of the earlier ones. -/
private theorem combine_offsets (P : ℕ → Branch → Set ℕ)
    (hc : ∀ p i, IsClopen {b | i ∈ P p b}) (n : ℕ) :
    ∃ T : Branch → Set ℕ, (∀ i, IsClopen {b | i ∈ T b}) ∧
      ∀ s, s ∈ Set.range T ↔ ∃ p ≤ n, s ∈ Set.range (P p) := by
  induction n with
  | zero => exact ⟨P 0, hc 0, by simp⟩
  | succ n ih =>
    obtain ⟨A, ha, hr⟩ := ih
    let tail (b : Branch) : Branch := fun i => b (i + 1)
    have ht : Continuous tail := continuous_pi fun i => continuous_apply (i + 1)
    let T (b : Branch) := if b 0 = true then P (n + 1) (tail b) else A (tail b)
    refine ⟨T, fun i => ?_, fun s => ⟨?_, ?_⟩⟩
    · let U : Set Branch := {b | b 0 = true}
      have hu : IsClopen U := (isClopen_discrete {true}).preimage (continuous_apply 0)
      have eq : {b | i ∈ T b} = (U ∩ tail ⁻¹' {b | i ∈ P (n + 1) b}) ∪
          (Uᶜ ∩ tail ⁻¹' {b | i ∈ A b}) := by
        ext b
        by_cases h : b 0 = true <;> simp [T, U, h]
      rw [eq]
      exact (hu.inter ((hc _ _).preimage ht)).union (hu.compl.inter ((ha _).preimage ht))
    · rintro ⟨b, rfl⟩
      unfold T
      split
      · exact ⟨_, le_rfl, Set.mem_range_self _⟩
      · obtain ⟨p, hp, hs⟩ := (hr _).mp (Set.mem_range_self (tail b))
        exact ⟨p, Nat.le_succ_of_le hp, hs⟩
    · rintro ⟨p, hp, hs⟩
      rcases Nat.le_or_eq_of_le_succ hp with h | rfl
      · obtain ⟨b, rfl⟩ := (hr _).mpr ⟨p, h, hs⟩
        exact ⟨fun i => Nat.casesOn i false b, rfl⟩
      · obtain ⟨b, rfl⟩ := hs
        exact ⟨fun i => Nat.casesOn i true b, rfl⟩

/-- Use all offsets below d and every admissible selection of blocks at each offset. -/
theorem exists_blockTrace {d : ℕ} (hd : 0 < d) (g : ℕ → ℕ) :
    ∃ T : Branch → Set ℕ, (∀ i, IsClopen {b | i ∈ T b}) ∧ (∀ b, (T b).Finite) ∧
      (∀ b, d ∣ (T b).ncard) ∧ ∅ ∈ Set.range T ∧
      ∀ s : Set ℕ, s ∈ Set.range T ↔ ∃ p : ℕ, p < d ∧
        ∃ S ∈ capacityFamily (fun j => g (p + d * j)), s = blockTrace d p S := by
  let cap (p j : ℕ) := g (p + d * j)
  have select (p : ℕ) : ∃ B : Branch → Set ℕ,
      (∀ i, IsClopen {b | i ∈ B b}) ∧ Set.range B = capacityFamily (cap p) := by
    obtain ⟨he, _, hdown, hc⟩ := capacityFamily_properties (cap p)
    exact parametrize_hereditary he hdown hc
  choose B htest hrange using select
  let P (p : ℕ) (b : Branch) := blockTrace d p (B p b)
  have hc (p i : ℕ) : IsClopen {b | i ∈ P p b} := by
    by_cases hi : p ≤ i
    · simpa [P, blockTrace, hi] using htest p ((i - p) / d)
    · simp [P, blockTrace, hi, isClopen_empty]
  obtain ⟨T, ht, hr⟩ := combine_offsets P hc (d - 1)
  have range_T (s : Set ℕ) : s ∈ Set.range T ↔ ∃ p : ℕ, p < d ∧
      ∃ S ∈ capacityFamily (cap p), s = blockTrace d p S := by
    rw [hr]
    constructor
    · rintro ⟨p, hp, b, rfl⟩
      exact ⟨p, by omega, B p b, (hrange p) ▸ Set.mem_range_self b, rfl⟩
    · rintro ⟨p, hp, S, hs, rfl⟩
      rw [← hrange p] at hs
      obtain ⟨b, rfl⟩ := hs
      exact ⟨p, by omega, b, rfl⟩
  have good (b : Branch) : (T b).Finite ∧ d ∣ (T b).ncard := by
    obtain ⟨p, _, S, hs, heq⟩ := (range_T _).mp (Set.mem_range_self b)
    rw [heq]
    have h := blockTrace_card hd p ((capacityFamily_properties (cap p)).2.1 S hs)
    exact ⟨h.1, S.ncard, h.2⟩
  refine ⟨T, ht, fun b => (good b).1, fun b => (good b).2, ?_, range_T⟩
  exact (range_T _).mpr ⟨0, hd, ∅, (capacityFamily_properties (cap 0)).1,
    by simp [blockTrace]⟩

end InfiniteFamilies
