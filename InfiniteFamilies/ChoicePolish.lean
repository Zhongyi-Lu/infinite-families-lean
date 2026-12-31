import InfiniteFamilies.ChoiceGdelta
import Mathlib.Topology.MetricSpace.Polish

/-!
The choice space is Polish, and every compact subset has empty relative
interior. At coordinate n, raise the budget beyond the compact projection
while fixing every earlier coordinate. The resulting sequence converges
to the original choice.
-/

namespace InfiniteFamilies

open Filter Topology TopologicalSpace

variable {X : Set Branch} {L J P : Set (Set ℕ)}

theorem polishSpace_choices (X : Set Branch) (L J P : Set (Set ℕ)) :
    PolishSpace (choiceSpace X L J P) := by
  have : PolishSpace (Branch × (ℕ → ℕ)) := PolishSpace.mk
  exact (isGdelta_choiceSpace X L J P).polishSpace

/-- A compact projection uses finitely many values at each budget index. -/
theorem interior_compact_choices {C : Set (choiceSpace X L J P)} (hc : IsCompact C) :
    interior C = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro q hq
  let eval (n : ℕ) (a : choiceSpace X L J P) := a.val.2 n
  have bound (n : ℕ) : ∃ m, ∀ a ∈ C, eval n a ≤ m := by
    have cont : Continuous (eval n) :=
      (continuous_apply n).comp (continuous_snd.comp continuous_subtypeVal)
    obtain ⟨m, hm⟩ := (hc.image cont).finite_of_discrete.exists_le
    exact ⟨m, fun a ha => hm _ (Set.mem_image_of_mem _ ha)⟩
  choose M hM using bound
  let w := q.val.2
  have h : LimitsCompatible {i | q.val.1 i = true} w X L J P := q.property
  obtain ⟨_, hp, _⟩ := (global_budget_iff _ _ _).mp h.2.2.2.1
  obtain ⟨v, hv, _⟩ := exists_unique_failure_budget hp.univ
  obtain ⟨hw, vw, unb, two⟩ := (h.changeBudget hv w).mp h
  let u (n i : ℕ) := max (w i) (if i < n then 0 else M n + 1)
  have ok (n : ℕ) : LimitsCompatible {i | q.val.1 i = true} (u n) X L J P := by
    have le : w ≤ u n := fun _ => le_max_left _ _
    refine (h.changeBudget hv _).mpr ⟨?_, vw.trans le, ?_, ?_⟩
    · intro i j hij
      unfold u
      apply max_le_max (hw hij)
      split_ifs <;> omega
    · rintro hl ⟨m, hm⟩
      exact unb hl ⟨m, fun i => (le i).trans (hm i)⟩
    · intro hj
      obtain ⟨i, hi⟩ := two hj
      exact ⟨i, hi.trans (le i)⟩
  let f (n : ℕ) : choiceSpace X L J P := ⟨(q.val.1, u n), ok n⟩
  have converges : Tendsto f atTop (𝓝 q) := by
    apply tendsto_subtype_rng.mpr
    have second : Tendsto u atTop (𝓝 w) := by
      refine tendsto_pi_nhds.mpr fun i => tendsto_nhds_of_eventually_eq ?_
      exact (eventually_gt_atTop i).mono fun n hn => by simp [u, hn]
    exact (tendsto_const_nhds (x := q.val.1)).prodMk_nhds second
  have eventual : ∀ᶠ n in atTop, f n ∈ C := converges (mem_interior_iff_mem_nhds.mp hq)
  obtain ⟨n, hn⟩ := eventual.exists
  have bad : u n n ≤ M n := hM n _ hn
  simp [u] at bad

end InfiniteFamilies
