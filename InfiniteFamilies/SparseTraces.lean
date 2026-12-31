import InfiniteFamilies.TraceThreshold
import InfiniteFamilies.ShiftTrace
import InfiniteFamilies.VariableBlocks
import InfiniteFamilies.Spectrum

/-!
Reduce an arbitrary infinite spectrum to its translate starting at zero.
If the costs are bounded, fill the translation deficit with a finite pool
of labels in the final plateau. Otherwise it can be filled by common labels.
-/

namespace InfiniteFamilies

/-- Traces for the translated spectrum S - min S. They have uniformly
bounded size whenever the capacity g has a uniform bound. -/
theorem exists_reduced_traces {S : Set ℕ} (hS : S.Infinite) {g : ℕ → ℕ}
    (hg : Monotone g) :
    ∃ (m : ℕ) (T : Branch → Set ℕ), IsLeast S m ∧ ClopenTests T ∧
      (∀ b, (T b).Finite) ∧ (∀ b, m + (T b).ncard ∈ S) ∧ TraceThreshold T g ∧
      ((∃ M, ∀ i, g i ≤ M) → ∃ N, ∀ b, (T b).ncard ≤ N) := by
  let f := Nat.nth (fun n => n ∈ S)
  have hmono : StrictMono f := Nat.nth_strictMono (p := fun n => n ∈ S) hS
  have hr : Set.range f = S := Nat.range_nth_of_infinite (p := fun n => n ∈ S) hS
  have mem (j : ℕ) : f j ∈ S := hr ▸ Set.mem_range_self j
  have le (j : ℕ) : f 0 ≤ f j := hmono.monotone (Nat.zero_le _)
  have least : IsLeast S (f 0) := by
    refine ⟨mem 0, ?_⟩
    intro n hn
    rw [← hr] at hn
    obtain ⟨j, rfl⟩ := hn
    exact le j
  let s (j : ℕ) := f j - f 0
  have hs : StrictMono s := by
    intro i j h
    have := le i
    have := hmono h
    unfold s
    omega
  obtain ⟨T, ht, hf, hsize, cover, sparse⟩ :=
    exists_variable_blocks s g hs (Nat.sub_self _) hg
  refine ⟨f 0, T, least, ht, hf, ?_, traceThreshold_of_spacing s cover sparse, ?_⟩
  · intro b
    obtain ⟨j, hj, _⟩ := hsize b
    rw [hj, show f 0 + s j = f j from Nat.add_sub_of_le (le j)]
    exact mem j
  · rintro ⟨M, hM⟩
    refine ⟨s M, fun b => ?_⟩
    rcases Set.eq_empty_or_nonempty (T b) with he | ⟨i, hi⟩
    · rw [he, Set.ncard_empty]
      exact Nat.zero_le _
    obtain ⟨j, hj, hcap⟩ := hsize b
    exact hj.le.trans (hs.monotone ((hcap i hi).trans (hM i)))

/-- In the bounded case restore the minimum size without omitting any label
from the enumeration, even if the required spectrum does not contain zero. -/
theorem exists_bounded_traces {S : Set ℕ} (hS : S.Infinite) {g : ℕ → ℕ}
    (hg : Monotone g) (hbound : ∃ M, ∀ i, g i ≤ M) :
    ∃ P : Branch → Set ℕ, ClopenTests P ∧ (∀ b, (P b).Finite) ∧
      (∀ b, (P b).ncard ∈ S) ∧ TraceThreshold P g := by
  obtain ⟨m, T, _, ht, hf, hsize, threshold, uniform⟩ := exists_reduced_traces hS hg
  obtain ⟨N, hN⟩ := uniform hbound
  obtain ⟨M, hM⟩ := hbound
  have hb : BddAbove (Set.range g) := ⟨M, by rintro _ ⟨i, rfl⟩; exact hM i⟩
  obtain ⟨L, hL⟩ := Nat.sSup_mem (Set.range_nonempty g) hb
  obtain ⟨P, B, hp, fin, sizes, sub, pool, late⟩ := exists_pool_padding T ht hf m N L hN
  refine ⟨P, hp, fin, fun b => (sizes b).symm ▸ hsize b, threshold.pad B sub pool ?_⟩
  intro i hi j
  have top : g j ≤ sSup (Set.range g) := le_csSup hb (Set.mem_range_self j)
  rw [← hL] at top
  exact top.trans (hg (late i hi))

/-- The enumeration of cost-bearing labels may skip at most q labels.
A bounded sequence needs no omissions. For arbitrary sequences, a common
initial segment of length min S suffices. -/
theorem exists_profile_traces {S : Set ℕ} (hS : S.Infinite) {g : ℕ → ℕ}
    (hg : Monotone g) {q : ℕ}
    (allow : (∃ n ∈ S, n ≤ q) ∨ ∃ M, ∀ i, g i ≤ M) :
    ∃ (P : Branch → Set ℕ) (a : ℕ ↪ ℕ), ClopenTests P ∧ (∀ b, (P b).Finite) ∧
      (∀ b, (P b).ncard ∈ S) ∧
      (∀ e : ℕ ↪ ℕ, (Set.range e \ Set.range (a.trans e)).Finite ∧
        (Set.range e \ Set.range (a.trans e)).ncard ≤ q) ∧
      ∀ (e : ℕ ↪ ℕ) (D : Finset ℕ) (k : ℕ),
        (∃ t : Finset ℕ, t.card ≤ k ∧ (∀ i ∈ t, e i ∉ D) ∧ ∀ b, ¬ (t : Set ℕ) ⊆ P b) ↔
          ∃ i, (a.trans e) i ∉ D ∧ g i < k := by
  rcases allow with ⟨n, hn, nq⟩ | hbound
  · obtain ⟨m, T, least, ht, hf, size, threshold, _⟩ := exists_reduced_traces hS hg
    obtain ⟨P, a, hp, fin, card, hskip, cost⟩ := exists_shift_trace ht hf threshold m
    refine ⟨P, a, hp, fin, fun b => (card b).symm ▸ size b, fun e => ?_, cost⟩
    exact ⟨(hskip e).1, (hskip e).2.le.trans ((least.2 hn).trans nq)⟩
  · obtain ⟨P, hp, fin, size, cost⟩ := exists_bounded_traces hS hg hbound
    refine ⟨P, Function.Embedding.refl _, hp, fin, size, fun e => ?_, cost⟩
    change (Set.range e \ Set.range e).Finite ∧ (Set.range e \ Set.range e).ncard ≤ q
    rw [Set.sdiff_self, Set.ncard_empty]
    exact ⟨Set.finite_empty, Nat.zero_le _⟩

end InfiniteFamilies
