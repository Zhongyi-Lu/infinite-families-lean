import InfiniteFamilies.DerivativeBudget
import InfiniteFamilies.LimitPresentation
import InfiniteFamilies.SpikeHull
import InfiniteFamilies.SpikeSequence
import InfiniteFamilies.SpikeDerivative

/-!
Prescribing the limits of arbitrarily large maximal members. Adding a
sequence of incomparable faces preserves the three first-limit derivatives
and can even preserve the whole local cost curve.
-/

namespace InfiniteFamilies

variable {S : Set ℕ} {H K : Set (Set ℕ)} {v w : ℕ → ℕ} {X : Set Branch}

/-- Enlarge the large-support limit to any admissible closed family
between it and the original supports. All local costs stay unchanged. -/
theorem enlarge_largeLimits (hS : S.Infinite) (hp : TracePresentation S H)
    (hv : BudgetMatches (failureEdges H) v) (hne : X.Nonempty) (hc : IsClosed X)
    (hx : ∀ a ∈ X, {i | a i = true} ∈ H)
    (hsize : ∀ a ∈ X, ({i | a i = true} : Set ℕ).ncard ∈ S)
    (lim : largeLimits H ⊆ X) :
    ∃ K, H ⊆ K ∧ TracePresentation S K ∧ BudgetMatches (failureEdges K) v ∧
      largeLimits K = X ∧ tailLinks K = tailLinks H ∧
      strongOmega K = strongOmega H ∧ cbOmega K = cbOmega H := by
  obtain ⟨hw, pos⟩ := hv.monotone_pos hp.univ
  have h := (global_budget_iff S H v).mpr ⟨hS, hp, hw, pos, v, hv, le_rfl⟩
  obtain ⟨G, sub, down, ext, g, protect⟩ := exists_budget_guard h False False.elim
  obtain ⟨a, B, ha, often, valid, anti, agree, keep⟩ :=
    exists_spike_sequence hS hp hne hx g sub (fun A hA hf => (ext A hA hf).1)
  let K := H ∪ {s | ∃ n, s ⊆ (B n : Set ℕ)}
  obtain ⟨hk, eq, early⟩ := spike_hull hS hp hc hx hsize lim a B ha often
    (fun n => ⟨(valid n).1, (valid n).2.2⟩) anti agree
  have inc : H ⊆ K := Set.subset_union_left
  have allowed : K ⊆ G := by
    rintro A (hA | ⟨n, hn⟩)
    · exact sub hA
    exact down _ (valid n).2.1 A hn
  have windows : WindowAgreement H K g := by
    intro t small
    refine ⟨?_, fun ht => inc ht⟩
    rintro (hA | ⟨n, hn⟩)
    · exact hA
    exact keep n t (by exact_mod_cast hn) small
  obtain ⟨_, _, _, _, u, hu, le⟩ := (global_budget_iff S K v).mp (protect K hk allowed windows)
  have same := le_antisymm le (failure_budget_mono hp.univ hk.univ hv hu inc)
  exact ⟨K, inc, hk, same ▸ hu, eq, derivatives_eq_of_spikes hp hk B rfl early⟩

/-- The same construction preserves feasibility of any specified global budget. -/
theorem GlobalBudget.enlarge (h : GlobalBudget S H w) (hne : X.Nonempty) (hc : IsClosed X)
    (hx : ∀ a ∈ X, {i | a i = true} ∈ H)
    (hsize : ∀ a ∈ X, ({i | a i = true} : Set ℕ).ncard ∈ S)
    (lim : largeLimits H ⊆ X) :
    ∃ K, GlobalBudget S K w ∧ largeLimits K = X ∧ tailLinks K = tailLinks H ∧
      strongOmega K = strongOmega H ∧ cbOmega K = cbOmega H := by
  obtain ⟨hS, hp, hw, pos, v, hv, le⟩ := (global_budget_iff _ _ _).mp h
  obtain ⟨K, _, hk, hb, hlim, keep⟩ := enlarge_largeLimits hS hp hv hne hc hx hsize lim
  exact ⟨K, (global_budget_iff _ _ _).mpr ⟨hS, hk, hw, pos, v, hb, le⟩, hlim, keep⟩

theorem largeLimits_powerset {A : Set ℕ} (fin : A.Finite) :
    largeLimits (Set.powerset A) = ∅ := by
  have eq : largeMaximalPatterns (Set.powerset A) (A.ncard+1) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro b hb
    exact (Nat.not_succ_le_self _) (hb.2.trans (Set.ncard_le_ncard hb.1.1 fin))
  apply Set.eq_empty_of_forall_notMem
  intro b hb
  have := Set.mem_iInter.mp hb (A.ncard + 1)
  rwa [eq, closure_empty] at this

theorem global_budget_empty_limits (hS : S.Infinite) (hw : Monotone w) (pos : ∀ i, 0 < w i) :
    ∃ K, GlobalBudget S K w ∧ largeLimits K = ∅ ∧ tailLinks K = ∅ ∧
      strongOmega K = ∅ ∧ cbOmega K = ∅ := by
  obtain ⟨n, hn⟩ := hS.nonempty
  let a := Finset.range n
  have hg := global_budget_powerset hS hw pos a.finite_toSet
    (by rw [Set.ncard_coe_finset, Finset.card_range]; exact hn)
  have hp := ((global_budget_iff _ _ _).mp hg).2.1
  have cb := cbOmega_powerset a.finite_toSet
  exact ⟨_, hg, largeLimits_powerset a.finite_toSet,
    Set.eq_empty_of_subset_empty ((tailLinks_subset_cbOmega hp.univ).trans cb.le),
    Set.eq_empty_of_subset_empty ((strongOmega_subset_cbOmega _).trans cb.le), cb⟩

/-- A nonempty prescribed large-limit space has exactly the budget
constraints of its downward closure, plus admissible sizes at every point. -/
theorem largeLimits_global_budget_iff (S : Set ℕ) (X : Set Branch) (w : ℕ → ℕ) :
    (∃ K, GlobalBudget S K w ∧ largeLimits K = X) ↔
      (X = ∅ ∧ S.Infinite ∧ Monotone w ∧ ∀ i, 0 < w i) ∨
      (X.Nonempty ∧ IsClosed X ∧ (∀ b ∈ X, ({i | b i = true} : Set ℕ).Finite ∧
        ({i | b i = true} : Set ℕ).ncard ∈ S) ∧ GlobalBudget S (layerDown X) w) := by
  constructor
  · rintro ⟨K, h, rfl⟩
    obtain ⟨hS, hp, hw, pos, _⟩ := (global_budget_iff _ _ _).mp h
    rcases (largeLimits K).eq_empty_or_nonempty with he | hn
    · exact Or.inl ⟨he, hS, hw, pos⟩
    obtain ⟨hc, hs, _⟩ := largeLimits_properties hS hp hn
    exact Or.inr ⟨hn, hc, hs, h.of_largeLimits hn⟩
  · rintro (⟨rfl, hS, hw, pos⟩ | ⟨hn, hc, hs, h⟩)
    · obtain ⟨K, hk, he, _⟩ := global_budget_empty_limits hS hw pos
      exact ⟨K, hk, he⟩
    obtain ⟨_, lim⟩ := largeLimits_layerDown_subset ((global_budget_iff _ _ _).mp h).1 hn hc hs
    obtain ⟨K, hk, he, _⟩ := h.enlarge hn hc (fun b hb => ⟨b, hb, Set.Subset.rfl⟩)
      (fun b hb => (hs b hb).2) lim
    exact ⟨K, hk, he⟩

end InfiniteFamilies
