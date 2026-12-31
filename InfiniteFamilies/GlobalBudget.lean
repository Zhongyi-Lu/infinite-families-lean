import InfiniteFamilies.Anchor
import InfiniteFamilies.GluedCover
import InfiniteFamilies.GluedModel
import InfiniteFamilies.JointProfile

/-!
The global budget curve need only dominate the curve forced by the center.
A second component realizes any such increase while the entire outside
pattern space, including the indexing of the center, stays prescribed.
-/

namespace InfiniteFamilies

variable {S : Set ℕ} {K : Set (Set ℕ)} {X : Set Branch} {w v : ℕ → ℕ}

/-- Global optimal costs, with no assumption about where the worst case occurs. -/
def GlobalBudget (S : Set ℕ) (K : Set (Set ℕ)) (w : ℕ → ℕ) : Prop :=
  ∃ F z e, SpectrumModel S F z e ∧ FailedTests F {x | x 0 = false} e = K ∧
    ∀ r k, RobustWidth F {x | x 0 = false} r k ↔ w r ≤ k

/-- Any increase of a local budget curve to a positive nondecreasing curve
can be implemented using a finite anchor in the first component. -/
theorem amplify_budget {F : Branch → Set ℕ} {z : Branch} {e : ℕ ↪ ℕ} {W : Set ℕ}
    (hS : S.Infinite) (hm : SpectrumModel S F z e)
    (hk : FailedTests F {x | x 0 = false} e = K)
    (hf : W.Finite) (hs : ∀ x, (F x ∩ W).ncard ∈ S)
    (ha : ∃ y : Branch, y 0 ≠ false ∧ F z ∩ W = F z ∩ F y)
    (extra : ∀ x, x ≠ z → ∀ D : Finset ℕ, ∃ i ∈ F x, i ∉ D ∧ ∀ y, i ∈ F y → x 0 = y 0)
    (hb : BudgetMatches (failureEdges K) v) (hle : v ≤ w)
    (hw : Monotone w) (hp : ∀ i, 0 < w i) :
    ∃ J u a, SpectrumModel S J u a ∧ FailedTests J {x | x 0 = false} a = K ∧
      outsidePatterns J {x | x 0 = false} a = outsidePatterns F {x | x 0 = false} e ∧
      ∀ r k, RobustWidth J {x | x 0 = false} r k ↔ w r ≤ k := by
  let R := {n : ℕ | W.ncard + n ∈ S}
  have inf : R.Infinite := by
    intro fin
    obtain ⟨M, hM⟩ := fin.bddAbove
    obtain ⟨m, hs', h⟩ := hS.exists_gt (W.ncard + M)
    have hmem : m - W.ncard ∈ R := by
      change W.ncard + (m - W.ncard) ∈ S
      rwa [Nat.add_sub_of_le (by omega)]
    have := hM hmem
    omega
  obtain ⟨G, hg, cg, sg, rob⟩ := (spectrum_robust_width_iff R w).mp ⟨inf, hw, hp⟩
  have hj := glued_model hm hg cg.continuous hf hs (fun _ hn => (sg ▸ hn : _ ∈ R))
  obtain ⟨y, hy, eq⟩ := ha
  have sub : ∃ y : Branch, y 0 ≠ false ∧ F z ∩ W ⊆ F y :=
    ⟨y, hy, eq.le.trans Set.inter_subset_right⟩
  refine ⟨_, _, _, hj, (glued_failed_tests hm.2.2.2.2 sub).trans hk,
    glued_outsidePatterns ⟨y, hy, ?_⟩, ?_⟩
  · ext i
    have hi : e i ∈ F z := hm.2.2.2.2.symm ▸ Set.mem_range_self i
    exact ⟨fun h => (eq.le ⟨hi, h⟩).2, fun h => (eq.ge ⟨hi, h⟩).2⟩
  · intro r k
    have control := positiveCover_iff_center hm.2.2.2.1 hm.2.1.continuous extra
    have left : RobustWidth F {x | x 0 = false} r k ↔ v r ≤ k := by
      unfold RobustWidth
      simp only [control, certificate_budget_iff_failure hm.2.2.2.2 hk]
      exact hb r k
    rw [glued_robust_iff hm.2.1.continuous cg.continuous hj.2.1.continuous hf sub extra,
      left, rob]
    exact and_iff_right_of_imp fun h => (hle r).trans h

/-- The least closed set of outside traces still suffices at any allowable cost. -/
theorem realize_global_budget_minimal (hS : S.Infinite) (ht : TracePresentation S K)
    (hb : BudgetMatches (failureEdges K) v) (hle : v ≤ w)
    (hw : Monotone w) (hp : ∀ i, 0 < w i) :
    ∃ F z e, SpectrumModel S F z e ∧ FailedTests F {x | x 0 = false} e = K ∧
      outsidePatterns F {x | x 0 = false} e = closure (maximalPatterns K) ∧
      ∀ r k, RobustWidth F {x | x 0 = false} r k ↔ w r ≤ k := by
  obtain ⟨F, z, e, W, hm, hk, hx, hf, hs, ha, extra⟩ := exists_anchored_minimum hS ht
  obtain ⟨J, u, a, hj, hK, eq, h⟩ := amplify_budget hS hm hk hf hs ha extra hb hle hw hp
  exact ⟨J, u, a, hj, hK, eq.trans hx, h⟩

/-- Complete classification with prescribed failed tests and no center control. -/
theorem global_budget_iff (S : Set ℕ) (K : Set (Set ℕ)) (w : ℕ → ℕ) :
    GlobalBudget S K w ↔ S.Infinite ∧ TracePresentation S K ∧ Monotone w ∧
      (∀ i, 0 < w i) ∧ ∃ v, BudgetMatches (failureEdges K) v ∧ v ≤ w := by
  constructor
  · rintro ⟨F, z, e, hm, hk, h⟩
    obtain ⟨hS, ht⟩ := (spectrumModel_iff_presentation S K).mp ⟨F, z, e, hm, hk⟩
    obtain ⟨_, hw, hp⟩ := (spectrum_robust_width_iff S w).mpr
      ⟨F, hm.1, hm.2.1, hm.2.2.1, h⟩
    obtain ⟨v, hb, _⟩ := exists_unique_failure_budget ht.univ
    have hu : IsClopen {x : Branch | x 0 = false} :=
      (isClopen_discrete {false}).preimage (continuous_apply 0)
    exact ⟨hS, ht, hw, hp, v, hb,
      hb.le_of_robust hm.2.1.continuous hu hm.2.2.2.1 hm.2.2.2.2 hk h⟩
  · rintro ⟨hS, ht, hw, hp, v, hb, hle⟩
    obtain ⟨F, z, e, hm, hk, _, h⟩ := realize_global_budget_minimal hS ht hb hle hw hp
    exact ⟨F, z, e, hm, hk, h⟩

/-- If the two specifications can separately be realized with the same
spectrum and the same failure family, they admit one common model. -/
theorem global_budget_outside_iff (S : Set ℕ) (K : Set (Set ℕ))
    (w : ℕ → ℕ) (X : Set Branch) :
    (∃ F z e, SpectrumModel S F z e ∧ FailedTests F {x | x 0 = false} e = K ∧
      outsidePatterns F {x | x 0 = false} e = X ∧
      ∀ r k, RobustWidth F {x | x 0 = false} r k ↔ w r ≤ k) ↔
    GlobalBudget S K w ∧ X.Nonempty ∧ IsClosed X ∧
      (∀ b ∈ X, ({i | b i = true} : Set ℕ).Finite ∧ ({i | b i = true} : Set ℕ).ncard ∈ S) ∧
      ∀ s, s ∈ K ↔ ∃ b ∈ X, s ⊆ {i | b i = true} := by
  constructor
  · rintro ⟨F, z, e, hm, hk, hx, h⟩
    obtain ⟨_, hn, hc, hs⟩ := (outsidePatterns_iff S X).mp ⟨F, z, e, hm, hx⟩
    refine ⟨⟨F, z, e, hm, hk, h⟩, hn, hc, hs, fun s => ?_⟩
    rw [← hk, failedTests_iff_outside, hx]
  · rintro ⟨hg, ⟨p, hp⟩, hc, hs, hd⟩
    obtain ⟨hS, _, hmon, hpos, v, hb, hle⟩ := (global_budget_iff S K w).mp hg
    obtain ⟨F, z, e, W, hm, hx, hf, size, origin, extra⟩ := exists_anchored_exact hS hc hs hp
    have hk : FailedTests F {x | x 0 = false} e = K := by
      ext s
      rw [failedTests_iff_outside, hx, hd]
    have valid (x : Branch) : (F x ∩ W).ncard ∈ S := by
      rw [size]
      exact (hs p hp).2
    have actual : p ∈ outsidePatterns F {x | x 0 = false} e := hx.symm ▸ hp
    obtain ⟨y, hy, eq⟩ := actual
    have trace : {i | p i = true} = e ⁻¹' F y := by
      rw [← eq]
      exact Set.ext fun i => code_true_iff _ _ _
    have ha : F z ∩ W = F z ∩ F y := by
      rw [origin, trace, Set.image_preimage_eq_range_inter, hm.2.2.2.2]
    obtain ⟨J, u, a, hj, hK, heq, h⟩ := amplify_budget hS hm hk hf valid
      ⟨y, hy, ha⟩ extra hb hle hmon hpos
    exact ⟨J, u, a, hj, hK, heq.trans hx, h⟩

end InfiniteFamilies
