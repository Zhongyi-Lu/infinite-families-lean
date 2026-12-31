import InfiniteFamilies.JointLimits

/-!
A single zero pattern as the prescribed large-limit space. The ordinary
first-limit family consists of the empty face. The other two targets can
only be empty or contain that one face, giving three budget thresholds.
-/

namespace InfiniteFamilies

/-- The ordinary limit alone permits cost one. A nonempty strong limit
requires reaching two, and a nonempty uniform tail needs unbounded cost.
All three cases permit exactly the infinite spectra containing zero. -/
theorem minimal_joint_example_iff (S : Set ℕ) (w : ℕ → ℕ) (L J : Set (Set ℕ))
    (lj : L ⊆ J) (jp : J ⊆ {∅}) :
    (∃ K, GlobalBudget S K w ∧ largeLimits K = {fun _ : ℕ => false} ∧
      tailLinks K = L ∧ strongOmega K = J ∧ cbOmega K = {∅}) ↔
      S.Infinite ∧ 0 ∈ S ∧ Monotone w ∧ (∀ i, 0 < w i) ∧
        (L.Nonempty → ¬ ∃ M, ∀ i, w i ≤ M) ∧ (J.Nonempty → ∃ r, 2 ≤ w r) := by
  let z : Branch := fun _ => false
  have supp : {i | z i = true} = ∅ := by simp [z]
  rw [joint_limits_iff]
  constructor
  · rintro (⟨he, _⟩ | ⟨_, _, valid, budget, _, _, _, _, _, _, _, _, hu, hs⟩)
    · exact ((Set.singleton_nonempty _).ne_empty he).elim
    have zero := (valid z rfl).2
    rw [supp, Set.ncard_empty] at zero
    obtain ⟨hi, _, hw, pos, _⟩ := (global_budget_iff _ _ _).mp budget
    exact ⟨hi, zero, hw, pos, hu, hs⟩
  · rintro ⟨hi, zero, hw, pos, hu, hs⟩
    right
    have down : layerDown {z} = Set.powerset ∅ := by
      ext s
      constructor
      · rintro ⟨b, hb, sub⟩
        rwa [show b = z from hb, supp] at sub
      · exact fun h => ⟨z, rfl, by rwa [supp]⟩
    have budget := global_budget_powerset hi hw pos (Set.finite_empty (α := ℕ))
      (by rwa [Set.ncard_empty])
    rw [Set.powerset_empty] at budget
    have hp := ((global_budget_iff _ _ _).mp budget).2.1
    have maximal : closure (maximalPatterns {∅}) ⊆ ({z} : Set Branch) := by
      apply closure_minimal _ isClosed_singleton
      intro b hb
      have empty : {i | b i = true} = ∅ := hb.1
      exact show b = z from funext fun i =>
        Bool.eq_iff_iff.mpr ((Set.ext_iff.mp empty i).trans (Set.ext_iff.mp supp i).symm)
    have target (A : Set (Set ℕ)) (sub : A ⊆ {∅}) : LimitTarget S {z} A := by
      intro hn
      have eq := Set.eq_singleton_iff_nonempty_unique_mem.mpr
        ⟨hn, Set.subset_singleton_iff.mp sub⟩
      rw [eq]
      exact ⟨hp, maximal⟩
    have cb := cbOmega_powerset (Set.finite_empty (α := ℕ))
    rw [Set.powerset_empty] at cb down
    refine ⟨Set.singleton_nonempty z, isClosed_singleton, ?_, down.symm ▸ budget,
      target L (lj.trans jp), target J jp, fun _ => ⟨hp, maximal⟩, lj, jp, ?_, ?_, ?_, hu, hs⟩
    · rintro b hb
      rw [show b = z from hb, supp, Set.ncard_empty]
      exact ⟨Set.finite_empty, zero⟩
    · rw [down]
      exact (tailLinks_subset_cbOmega hp.univ).trans (cb.le.trans (Set.empty_subset _))
    · rw [down]
      exact (strongOmega_subset_cbOmega _).trans (cb.le.trans (Set.empty_subset _))
    · rw [down, cb]
      exact Set.empty_subset _

end InfiniteFamilies
