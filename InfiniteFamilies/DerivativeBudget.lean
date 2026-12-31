import InfiniteFamilies.SelectiveInverse
import InfiniteFamilies.TailBudget
import InfiniteFamilies.MatchShield

/-!
The three first-limit operators differ in their global cost restrictions.
A bounded curve has a terminal plateau. Preserving a matching of nonfaces
at that cost leaves enough freedom for ordinary extensions and, at cost
at least two, for all sufficiently late extensions.
-/

namespace InfiniteFamilies

variable {S : Set ℕ} {K L G : Set (Set ℕ)} {v w : ℕ → ℕ}

/-- A hereditary ambient constraint and finite windows suffice to keep
the global budget feasible for any admissible enlargement of L. -/
theorem exists_budget_guard (h : GlobalBudget S L w) (strong : Prop)
    (hs : strong → ∃ r, 2 ≤ w r) :
    ∃ G : Set (Set ℕ), L ⊆ G ∧ (∀ s ∈ G, ∀ t : Set ℕ, t ⊆ s → t ∈ G) ∧
      (∀ A ∈ G, A.Finite → (∀ n : ℕ, ∃ i ≥ n, insert i A ∈ G) ∧
        (strong → ∃ n : ℕ, ∀ i ≥ n, insert i A ∈ G)) ∧
      ∃ g : ℕ → ℕ, ∀ K, TracePresentation S K → K ⊆ G → WindowAgreement L K g →
        GlobalBudget S K w := by
  obtain ⟨hS, hp, hw, pos, v, hv, le⟩ := (global_budget_iff _ _ _).mp h
  by_cases hb : ∃ M, ∀ i, w i ≤ M
  · obtain ⟨G, sub, down, ext, g, protect⟩ :=
      exists_match_shield hp.univ hv le hw hb strong hs
    refine ⟨G, sub, down, ext, g, fun K hk inc agree => ?_⟩
    obtain ⟨u, hu, _⟩ := exists_unique_failure_budget hk.univ
    exact (global_budget_iff _ _ _).mpr ⟨hS, hk, hw, pos, u, hu,
      (budgetMatches_le_iff_avoid hk.univ hu w).mpr (protect K inc agree)⟩
  obtain ⟨g, protect⟩ := exists_budget_window hp.univ hv le hw hb
  refine ⟨Set.univ, Set.subset_univ _, fun _ _ _ _ => trivial,
    fun _ _ _ => ⟨fun n => ⟨n, le_rfl, trivial⟩, fun _ => ⟨0, fun _ _ => trivial⟩⟩,
    g, fun K hk _ agree => ?_⟩
  obtain ⟨u, hu, _⟩ := exists_unique_failure_budget hk.univ
  exact (global_budget_iff _ _ _).mpr ⟨hS, hk, hw, pos, u, hu, protect K hk.univ agree u hu⟩

/-- Ordinary and, when requested, strong inverse with minimal large limits. -/
theorem global_budget_selective_inverse (h : GlobalBudget S L w) (strong : Prop)
    (hs : strong → ∃ r, 2 ≤ w r) :
    ∃ K, GlobalBudget S K w ∧ cbOmega K = L ∧ (strong → strongOmega K = L) ∧
      largeLimits K = closure (maximalPatterns L) := by
  obtain ⟨hS, hp, _⟩ := (global_budget_iff _ _ _).mp h
  obtain ⟨G, sub, down, ext, g, protect⟩ := exists_budget_guard h strong hs
  obtain ⟨K, hk, inc, agree, cb, sd, lim⟩ := exists_selective_inverse hS hp sub down ext g
  exact ⟨K, protect K hk inc agree, cb, sd, lim⟩

theorem GlobalBudget.of_cbOmega (h : GlobalBudget S K w) (hne : (cbOmega K).Nonempty) :
    GlobalBudget S (cbOmega K) w := by
  obtain ⟨hS, hp, hw, pos, v, hv, le⟩ := (global_budget_iff _ _ _).mp h
  have hl := cbOmega_presentation hp hne
  obtain ⟨u, hu, _⟩ := exists_unique_failure_budget hl.univ
  exact (global_budget_iff _ _ _).mpr
    ⟨hS, hl, hw, pos, u, hu, (cbOmega_budget_le hp.univ hv hne hu).trans le⟩

theorem GlobalBudget.of_strongOmega (h : GlobalBudget S K w)
    (hne : (strongOmega K).Nonempty) :
    GlobalBudget S (strongOmega K) w ∧ ∃ r, 2 ≤ w r := by
  obtain ⟨hS, hp, hw, pos, v, hv, le⟩ := (global_budget_iff _ _ _).mp h
  have hl := strongOmega_presentation hp hne
  obtain ⟨u, hu, _⟩ := exists_unique_failure_budget hl.univ
  obtain ⟨r, hr⟩ := strongOmega_eventually_two hp.univ hv hne
  exact ⟨(global_budget_iff _ _ _).mpr
    ⟨hS, hl, hw, pos, u, hu, (strongOmega_budget_le hp.univ hv hne hu).trans le⟩,
    r, hr.trans (le r)⟩

/-- Ordinary first-limit targets require no additional budget condition. -/
theorem cbOmega_global_budget_iff (S : Set ℕ) (L : Set (Set ℕ)) (w : ℕ → ℕ) :
    (∃ K, GlobalBudget S K w ∧ cbOmega K = L) ↔
      (L = ∅ ∧ S.Infinite ∧ Monotone w ∧ ∀ i, 0 < w i) ∨ GlobalBudget S L w := by
  constructor
  · rintro ⟨K, h, rfl⟩
    rcases (cbOmega K).eq_empty_or_nonempty with he | hn
    · obtain ⟨hS, _, hw, pos, _⟩ := (global_budget_iff _ _ _).mp h
      exact Or.inl ⟨he, hS, hw, pos⟩
    exact Or.inr (h.of_cbOmega hn)
  · rintro (⟨rfl, hS, hw, pos⟩ | h)
    · obtain ⟨K, hk, _, _, hc⟩ := global_budget_empty_derivatives hS hw pos
      exact ⟨K, hk, hc⟩
    obtain ⟨K, hk, hc, _⟩ := global_budget_selective_inverse h False False.elim
    exact ⟨K, hk, hc⟩

/-- A nonempty strong first-limit target requires exactly one additional
threshold: the global curve eventually reaches two. -/
theorem strongOmega_global_budget_iff (S : Set ℕ) (L : Set (Set ℕ)) (w : ℕ → ℕ) :
    (∃ K, GlobalBudget S K w ∧ strongOmega K = L) ↔
      (L = ∅ ∧ S.Infinite ∧ Monotone w ∧ ∀ i, 0 < w i) ∨
      (GlobalBudget S L w ∧ ∃ r, 2 ≤ w r) := by
  constructor
  · rintro ⟨K, h, rfl⟩
    rcases (strongOmega K).eq_empty_or_nonempty with he | hn
    · obtain ⟨hS, _, hw, pos, _⟩ := (global_budget_iff _ _ _).mp h
      exact Or.inl ⟨he, hS, hw, pos⟩
    exact Or.inr (h.of_strongOmega hn)
  · rintro (⟨rfl, hS, hw, pos⟩ | ⟨h, hs⟩)
    · obtain ⟨K, hk, _, hd, _⟩ := global_budget_empty_derivatives hS hw pos
      exact ⟨K, hk, hd⟩
    obtain ⟨K, hk, _, hd, _⟩ := global_budget_selective_inverse h True (fun _ => hs)
    exact ⟨K, hk, hd trivial⟩

end InfiniteFamilies
