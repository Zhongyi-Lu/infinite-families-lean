import InfiniteFamilies.JointModel
import InfiniteFamilies.HitProfiles

/-!
The minimal nonfaces of the prescribed failure family determine a unique
local budget curve. It is attained by the minimal-trace model and is a
pointwise lower bound in every realization, even without center control.
-/

namespace InfiniteFamilies

variable {F : Branch → Set ℕ} {U : Set Branch} {z : Branch} {e : ℕ ↪ ℕ}
  {K : Set (Set ℕ)} {w v : ℕ → ℕ}

/-- Passing between labels and indices preserves the budget test. -/
theorem certificate_budget_iff_failure (he : F z = Set.range e)
    (hK : FailedTests F U e = K) (r k : ℕ) :
    (∀ D : Finset ℕ, D.card ≤ r → ¬ Hits (certificateEdges F U z k) D) ↔
      ∀ D : Finset ℕ, D.card ≤ r → ¬ Hits (failureEdges K k) D := by
  subst K
  constructor
  · intro h D hd hit
    apply h (D.image e) (Finset.card_image_le.trans hd)
    apply (hits_certificate_iff_failure he _ _).mpr
    have eq : (D.image e).preimage e e.injective.injOn = D := by
      ext i
      rw [Finset.mem_preimage]
      simp
    rwa [eq]
  · intro h D hd hit
    have size : (D.preimage e e.injective.injOn).card ≤ D.card :=
      Finset.card_le_card_of_injOn e (fun _ hi => Finset.mem_preimage.mp hi) e.injective.injOn
    exact h _ (size.trans hd) ((hits_certificate_iff_failure he D k).mp hit)

/-- Local thresholds bound any global profile from below, whether or not
other points impose additional restrictions. -/
theorem BudgetMatches.le_of_robust (h : BudgetMatches (failureEdges K) w)
    (hc : Continuous (code F)) (hu : IsClopen U) (hz : z ∈ U)
    (he : F z = Set.range e) (hK : FailedTests F U e = K)
    (rob : ∀ r k, RobustWidth F U r k ↔ v r ≤ k) : w ≤ v := by
  intro r
  apply (h r _).mp
  apply (certificate_budget_iff_failure he hK r _).mp
  exact (robustWidth_iff_no_transversal hc hu).mp ((rob r _).mpr le_rfl) z hz

private theorem budget_matches_iff (he : F z = Set.range e)
    (hK : FailedTests F U e = K)
    (control : ∀ D k, PositiveCover F U D k ↔ ¬ Hits (certificateEdges F U z k) D) :
    BudgetMatches (failureEdges K) w ↔ ∀ r k, RobustWidth F U r k ↔ w r ≤ k := by
  unfold BudgetMatches RobustWidth
  simp only [control, certificate_budget_iff_failure he hK]

/-- Classify simultaneous realization with the center determining all
deletions. The requested width itself is specified only at the budget level. -/
theorem controlled_budget_iff (S : Set ℕ) (K : Set (Set ℕ)) (w : ℕ → ℕ) :
    (∃ F z e, SpectrumModel S F z e ∧ FailedTests F {x | x 0 = false} e = K ∧
      (∀ D k, PositiveCover F {x | x 0 = false} D k ↔
        ¬ Hits (certificateEdges F {x | x 0 = false} z k) D) ∧
      ∀ r k, RobustWidth F {x | x 0 = false} r k ↔ w r ≤ k) ↔
    S.Infinite ∧ TracePresentation S K ∧ BudgetMatches (failureEdges K) w := by
  constructor
  · rintro ⟨F, z, e, hm, hK, control, rob⟩
    obtain ⟨hS, hp⟩ := (spectrumModel_iff_presentation S K).mp ⟨F, z, e, hm, hK⟩
    exact ⟨hS, hp, (budget_matches_iff hm.2.2.2.2 hK control).mpr rob⟩
  · rintro ⟨hS, hp, h⟩
    obtain ⟨F, z, e, hm, hK, _, control⟩ := realize_controlled_minimum hS hp
    exact ⟨F, z, e, hm, hK, control, (budget_matches_iff hm.2.2.2.2 hK control).mp h⟩

/-- Every nonempty compact hereditary family of finite sets has a unique
budget profile, independent of any prescribed spectrum. -/
theorem exists_unique_failure_budget (hp : TracePresentation Set.univ K) :
    ∃! w, BudgetMatches (failureEdges K) w := by
  obtain ⟨F, z, e, hm, hK, _, control⟩ := realize_controlled_minimum Set.infinite_univ hp
  have hu : IsClopen {x : Branch | x 0 = false} :=
    (isClopen_discrete {false}).preimage (continuous_apply 0)
  have proper : {x : Branch | x 0 = false} ≠ Set.univ := by
    intro h
    have : true = false := Set.eq_univ_iff_forall.mp h (fun _ => true)
    contradiction
  obtain ⟨w, _, hw⟩ := hm.1.exists_optimal_width hm.2.1.continuous hu ⟨z, hm.2.2.2.1⟩ proper
  have h : BudgetMatches (failureEdges K) w :=
    (budget_matches_iff hm.2.2.2.2 hK control).mpr hw
  refine ⟨w, h, fun v hv => funext fun r => le_antisymm ?_ ?_⟩
  · exact (hv r _).mp ((h r _).mpr le_rfl)
  · exact (h r _).mp ((hv r _).mpr le_rfl)

/-- Increasing the budget cannot reduce the required width. The empty
test fails in every admissible family, forcing positive cost. -/
theorem BudgetMatches.monotone_pos (hp : TracePresentation Set.univ K)
    (h : BudgetMatches (failureEdges K) w) : Monotone w ∧ ∀ r, 0 < w r := by
  constructor
  · intro i j hij
    exact (h i _).mp fun D hd => (h j _).mpr le_rfl D (hd.trans hij)
  · intro r
    by_contra! hr
    apply (h r _).mpr hr ∅ (Nat.zero_le _)
    intro t ht
    have eq : t = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ht.1)
    apply False.elim
    apply ht.2.1
    rw [eq, Finset.coe_empty]
    exact ((tracePresentation_iff _ _).mp hp).1

end InfiniteFamilies
