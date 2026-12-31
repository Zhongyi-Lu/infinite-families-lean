import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Equiv.Basic

/-!
Realize a nested family of thresholds by a permutation of all labels.
Finite sublevels determine each finite layer by subtraction. Once a sublevel
is infinite it must be the whole space. Exhaustion excludes labels that
never appear, even if every finite layer has the right size.
-/

namespace InfiniteFamilies

/-- A monotone natural-valued sequence can have an infinite sublevel
only if it has reached its last level by that threshold. -/
theorem sublevel_eq_univ_of_infinite {w : ℕ → ℕ} (hw : Monotone w) {k : ℕ}
    (hi : {i | w i ≤ k}.Infinite) : {i | w i ≤ k} = Set.univ := by
  refine Set.eq_univ_of_forall fun i => ?_
  change w i ≤ k
  by_contra hn
  apply hi
  exact (Set.finite_Iic_nat i).subset (fun j hj =>
    le_of_not_gt fun h => hn ((hw h.le).trans hj))

private theorem threshold_layer_card {A : ℕ → Set ℕ} {w f : ℕ → ℕ}
    (ha : Monotone A) (hw : Monotone w)
    (full : ∀ k, (A k).Infinite → A k = Set.univ)
    (count : ∀ k, (A k).encard = {i | w i ≤ k}.encard)
    (first : ∀ i k, f i ≤ k ↔ i ∈ A k) (k : ℕ) :
    {i | w i = k}.encard = {i | f i = k}.encard := by
  cases k with
  | zero =>
    have h : {i | f i = 0} = A 0 := by
      ext i
      rw [Set.mem_ofPred_eq, ← first]
      omega
    rw [h, count]
    simp
  | succ k =>
    let W (j : ℕ) := {i | w i ≤ j}
    have le : W k ⊆ W (k+1) := fun _ h => Nat.le_succ_of_le h
    have eqW : {i | w i = k+1} = W (k+1) \ W k := by
      ext i
      change w i = k+1 ↔ w i ≤ k+1 ∧ ¬ w i ≤ k
      omega
    have eqA : {i | f i = k+1} = A (k+1) \ A k := by
      ext i
      rw [Set.mem_sdiff, ← first, ← first, Set.mem_ofPred_eq]
      omega
    rw [eqW, eqA]
    rcases Set.finite_or_infinite (A k) with h | h
    · have hf : (W k).Finite := by
        by_contra hn
        exact h.not_infinite (Set.encard_eq_top_iff.mp
          ((count k).trans (Set.encard_eq_top hn)))
      rw [Set.encard_sdiff le hf, Set.encard_sdiff (ha (Nat.le_succ k)) h, count, count]
    · have hi : (W k).Infinite := Set.encard_eq_top_iff.mp
        ((count k).symm.trans (Set.encard_eq_top h))
      have hu : W k = Set.univ := sublevel_eq_univ_of_infinite hw hi
      simp [hu, full k h]

/-- Match every sublevel simultaneously. No boundedness assumption on w
is needed. In the unbounded case exhaustion is an independent requirement. -/
theorem exists_threshold_perm {A : ℕ → Set ℕ} {w : ℕ → ℕ}
    (ha : Monotone A) (hw : Monotone w)
    (full : ∀ k, (A k).Infinite → A k = Set.univ)
    (exh : ∀ i, ∃ k, i ∈ A k)
    (count : ∀ k, (A k).encard = {i | w i ≤ k}.encard) :
    ∃ σ : Equiv.Perm ℕ, ∀ k i, σ i ∈ A k ↔ w i ≤ k := by
  classical
  let f (i : ℕ) := Nat.find (exh i)
  have first (i k : ℕ) : f i ≤ k ↔ i ∈ A k :=
    ⟨fun h => ha h (Nat.find_spec (exh i)), Nat.find_min' (exh i)⟩
  have equiv (k : ℕ) : Nonempty ({i // w i = k} ≃ {i // f i = k}) := by
    have h := threshold_layer_card ha hw full count first k
    apply Cardinal.eq.mp
    rw [← Cardinal.ofENat_toENat (Cardinal.mk_le_aleph0 (α := {i // w i = k})),
      ← Cardinal.ofENat_toENat (Cardinal.mk_le_aleph0 (α := {i // f i = k}))]
    exact congrArg (fun n : ENat => (n : Cardinal.{0})) h
  let e := fun k => Classical.choice (equiv k)
  refine ⟨Equiv.ofFiberEquiv e, fun k i => ?_⟩
  rw [← first, Equiv.ofFiberEquiv_map (f := w) (g := f) e i]

/-- All solutions differ only by a permutation within equal-cost layers. -/
theorem threshold_perm_iff {A : ℕ → Set ℕ} {w : ℕ → ℕ}
    {σ : Equiv.Perm ℕ} (hσ : ∀ k i, σ i ∈ A k ↔ w i ≤ k) (τ : Equiv.Perm ℕ) :
    (∀ k i, τ i ∈ A k ↔ w i ≤ k) ↔
    ∃ ρ : Equiv.Perm ℕ, (∀ i, w (ρ i) = w i) ∧ τ = σ * ρ := by
  constructor
  · intro hτ
    let ρ := τ.trans σ.symm
    have comp (i : ℕ) : σ (ρ i) = τ i := σ.apply_symm_apply _
    refine ⟨ρ, fun i => ?_, Equiv.ext fun i => (comp i).symm⟩
    have le (k : ℕ) : w (ρ i) ≤ k ↔ w i ≤ k := by rw [← hσ, comp, hτ]
    exact le_antisymm ((le _).mpr le_rfl) ((le _).mp le_rfl)
  · rintro ⟨ρ, hp, rfl⟩ k i
    rw [Equiv.Perm.mul_apply, hσ, hp]

end InfiniteFamilies
