import InfiniteFamilies.LimitBudget
import InfiniteFamilies.ThinInverse
import InfiniteFamilies.DerivativeUnion

/-!
Simultaneously prescribing the three first-limit operators, the space of
limits of arbitrarily large maximal members, the spectrum and the global
budget. All families use the original coordinates, with no relabelling.
-/

namespace InfiniteFamilies

variable {S : Set ℕ} {L J P H G K A : Set (Set ℕ)} {w g : ℕ → ℕ} {X : Set Branch}

/-- A nonempty target must itself be presentable, and its maximal
members, including their limits, must be among the prescribed limits. -/
def LimitTarget (S : Set ℕ) (X : Set Branch) (L : Set (Set ℕ)) : Prop :=
  L.Nonempty → TracePresentation S L ∧ closure (maximalPatterns L) ⊆ X

/-- Read off all constraints without quantifying over an unknown preimage.
GlobalBudget for the known family layerDown X is tested by global_budget_iff. -/
def LimitsCompatible (S : Set ℕ) (w : ℕ → ℕ) (X : Set Branch)
    (L J P : Set (Set ℕ)) : Prop :=
  X.Nonempty ∧ IsClosed X ∧
    (∀ b ∈ X, ({i | b i = true} : Set ℕ).Finite ∧ ({i | b i = true} : Set ℕ).ncard ∈ S) ∧
    GlobalBudget S (layerDown X) w ∧
    LimitTarget S X L ∧ LimitTarget S X J ∧ LimitTarget S X P ∧
    L ⊆ J ∧ J ⊆ P ∧
    tailLinks (layerDown X) ⊆ L ∧ strongOmega (layerDown X) ⊆ J ∧ cbOmega (layerDown X) ⊆ P ∧
    (L.Nonempty → ¬ ∃ M, ∀ i, w i ≤ M) ∧ (J.Nonempty → ∃ r, 2 ≤ w r)

theorem LimitTarget.subset (h : LimitTarget S X L) : L ⊆ layerDown X := by
  intro A ha
  obtain ⟨hp, lim⟩ := h ⟨A, ha⟩
  obtain ⟨a, hm, sub⟩ := exists_maximal_pattern ((tracePresentation_iff _ _).mp hp).2.2.2.1 ha
  exact ⟨a, lim (subset_closure hm), sub⟩

theorem monotone_strongOmega : Monotone strongOmega := by
  intro K H h A ha
  exact Set.mem_iInter.mpr fun n => (monotone_strongDerivative.iterate n) h (Set.mem_iInter.mp ha n)

theorem monotone_cbOmega : Monotone cbOmega := by
  intro K H h A ha
  exact Set.mem_iInter.mpr fun n => (monotone_appendDerivative.iterate n) h (Set.mem_iInter.mp ha n)

/-- Necessity includes the derivatives already forced by the downward
closure of the prescribed large-support limits. -/
theorem limitsCompatible_of_global (h : GlobalBudget S K w) (hne : (largeLimits K).Nonempty) :
    LimitsCompatible S w (largeLimits K) (tailLinks K) (strongOmega K) (cbOmega K) := by
  obtain ⟨hS, hp, _⟩ := (global_budget_iff _ _ _).mp h
  obtain ⟨hc, size, _, sub⟩ := largeLimits_properties hS hp hne
  exact ⟨hne, hc, size, h.of_largeLimits hne,
    fun hn => ⟨tailLinks_presentation hp hn,
      closure_maximal_subset_largeLimits hp.univ (Or.inl rfl)⟩,
    fun hn => ⟨strongOmega_presentation hp hn,
      closure_maximal_subset_largeLimits hp.univ (Or.inr (Or.inl rfl))⟩,
    fun hn => ⟨cbOmega_presentation hp hn,
      closure_maximal_subset_largeLimits hp.univ (Or.inr (Or.inr rfl))⟩,
    tailLinks_subset_strongOmega hp.univ, strongOmega_subset_cbOmega K,
    monotone_tailLinks sub, monotone_strongOmega sub, monotone_cbOmega sub,
    fun hn => (h.of_tailLinks hn).2, fun hn => (h.of_strongOmega hn).2⟩

private def Extension (S : Set ℕ) (X : Set Branch) (G : Set (Set ℕ))
    (g : ℕ → ℕ) (K : Set (Set ℕ)) : Prop :=
  TracePresentation S K ∧ layerDown X ⊆ K ∧ K ⊆ G ∧
    WindowAgreement (layerDown X) K g ∧ largeLimits K ⊆ X

private theorem extend_union (h : Extension S X G g K) (target : LimitTarget S X L)
    (ha : TracePresentation S A) (inc : A ⊆ G) (keep : WindowAgreement L A g)
    (lim : largeLimits A = closure (maximalPatterns L)) (hne : L.Nonempty) :
    Extension S X G g (K ∪ A) := by
  obtain ⟨hk, base, good, agr, old⟩ := h
  refine ⟨hk.union ha, base.trans Set.subset_union_left, Set.union_subset good inc, ?_,
    (largeLimits_union_subset K A).trans
      (Set.union_subset old (lim.le.trans (target hne).2))⟩
  intro t small
  exact ⟨fun ht => ht.elim (agr t small).mp (fun ht => target.subset ((keep t small).mp ht)),
    fun ht => Or.inl (base ht)⟩

private theorem joint_guard (h : GlobalBudget S H w)
    (hu : L.Nonempty → ¬ ∃ M, ∀ i, w i ≤ M) (hs : J.Nonempty → ∃ r, 2 ≤ w r) :
    ∃ G : Set (Set ℕ), H ⊆ G ∧ (∀ s ∈ G, ∀ t : Set ℕ, t ⊆ s → t ∈ G) ∧
      (∀ A ∈ G, A.Finite → (∀ n : ℕ, ∃ i ≥ n, insert i A ∈ G) ∧
        (J.Nonempty → ∃ n : ℕ, ∀ i ≥ n, insert i A ∈ G)) ∧
      (L.Nonempty → G = Set.univ) ∧
      ∃ g : ℕ → ℕ, ∀ K, TracePresentation S K → K ⊆ G → WindowAgreement H K g →
        GlobalBudget S K w := by
  by_cases hn : L.Nonempty
  · obtain ⟨hS, hp, hw, pos, v, hv, le⟩ := (global_budget_iff _ _ _).mp h
    obtain ⟨g, protect⟩ := exists_budget_window hp.univ hv le hw (hu hn)
    refine ⟨Set.univ, Set.subset_univ _, fun _ _ _ _ => trivial,
      fun _ _ _ => ⟨fun n => ⟨n, le_rfl, trivial⟩, fun _ => ⟨0, fun _ _ => trivial⟩⟩,
      fun _ => rfl, g, fun K hk _ agree => ?_⟩
    obtain ⟨u, hb, _⟩ := exists_unique_failure_budget hk.univ
    exact (global_budget_iff _ _ _).mpr ⟨hS, hk, hw, pos, u, hb, protect K hk.univ agree u hb⟩
  obtain ⟨G, sub, down, ext, guard⟩ := exists_budget_guard h J.Nonempty hs
  exact ⟨G, sub, down, ext, fun he => (hn he).elim, guard⟩

/-- Construct the three targets in order. The first component controls
all three operators, the second adds no new uniform tails, and the last
adds neither new uniform tails nor new strong limits. -/
theorem LimitsCompatible.realize (h : LimitsCompatible S w X L J P) :
    ∃ K, GlobalBudget S K w ∧ largeLimits K = X ∧ tailLinks K = L ∧
      strongOmega K = J ∧ cbOmega K = P := by
  obtain ⟨hn, hc, size, hg, lt, jt, pt, lj, jp, tl, sj, cp, hu, hs⟩ := h
  obtain ⟨hS, hp, _⟩ := (global_budget_iff _ _ _).mp hg
  obtain ⟨G, sub, down, grow, full, g, protect⟩ := joint_guard hg hu hs
  let H := layerDown X
  have start : Extension S X G g H :=
    ⟨hp, Set.Subset.rfl, sub, fun _ _ => Iff.rfl, (largeLimits_layerDown_subset hS hn hc size).2⟩
  have first : ∃ K, Extension S X G g K ∧ tailLinks K = L ∧
      strongOmega K ⊆ J ∧ cbOmega K ⊆ P := by
    rcases L.eq_empty_or_nonempty with he | hl
    · exact ⟨H, start, Set.Subset.antisymm tl (he.le.trans (Set.empty_subset _)), sj, cp⟩
    obtain ⟨A, ha, t, s, c, keep, lim⟩ := exists_protected_inverse_exact hS (lt hl).1 g
    have inc : A ⊆ G := (full hl).symm ▸ Set.subset_univ A
    refine ⟨H ∪ A, extend_union start lt ha inc keep lim hl, ?_, ?_, ?_⟩
    · rw [tailLinks_union hp ha, t, Set.union_eq_self_of_subset_left tl]
    · rw [strongOmega_union_of_presentation hp ha, s]
      exact Set.union_subset sj lj
    · rw [cbOmega_union hp ha, c]
      exact Set.union_subset cp (lj.trans jp)
  have second : ∃ K, Extension S X G g K ∧ tailLinks K = L ∧
      strongOmega K = J ∧ cbOmega K ⊆ P := by
    obtain ⟨K, hk, tk, sk, ck⟩ := first
    rcases J.eq_empty_or_nonempty with he | hj
    · exact ⟨K, hk, tk, Set.Subset.antisymm sk (he.le.trans (Set.empty_subset _)), ck⟩
    obtain ⟨A, ha, inc, keep, c, s, t, lim⟩ := exists_thin_strong_inverse hS (jt hj).1
      (jt.subset.trans sub) down (fun B hb hf => (grow B hb hf).2 hj) g
    refine ⟨K ∪ A, extend_union hk jt ha inc keep lim hj, ?_, ?_, ?_⟩
    · rw [tailLinks_union hk.1 ha, tk, t]
      exact Set.union_eq_self_of_subset_right ((monotone_tailLinks jt.subset).trans tl)
    · rw [strongOmega_union_of_presentation hk.1 ha, s, Set.union_eq_self_of_subset_left sk]
    · rw [cbOmega_union hk.1 ha, c]
      exact Set.union_subset ck jp
  have third : ∃ K, Extension S X G g K ∧ tailLinks K = L ∧
      strongOmega K = J ∧ cbOmega K = P := by
    obtain ⟨K, hk, tk, sk, ck⟩ := second
    rcases P.eq_empty_or_nonempty with he | hp'
    · exact ⟨K, hk, tk, sk, Set.Subset.antisymm ck (he.le.trans (Set.empty_subset _))⟩
    obtain ⟨A, ha, inc, keep, c, s, t, lim⟩ := exists_thin_cb_inverse hS (pt hp').1
      (pt.subset.trans sub) down (fun B hb hf => (grow B hb hf).1) g
    refine ⟨K ∪ A, extend_union hk pt ha inc keep lim hp', ?_, ?_, ?_⟩
    · rw [tailLinks_union hk.1 ha, tk, t]
      exact Set.union_eq_self_of_subset_right ((monotone_tailLinks pt.subset).trans tl)
    · rw [strongOmega_union_of_presentation hk.1 ha, sk, s]
      exact Set.union_eq_self_of_subset_right ((monotone_strongOmega pt.subset).trans sj)
    · rw [cbOmega_union hk.1 ha, c, Set.union_eq_self_of_subset_left ck]
  obtain ⟨K, ⟨hk, base, good, agr, lim⟩, tk, sk, ck⟩ := third
  obtain ⟨F, hf, eq, t, s, c⟩ := (protect K hk good agr).enlarge hn hc
    (fun b hb => base ⟨b, hb, Set.Subset.rfl⟩) (fun b hb => (size b hb).2) lim
  exact ⟨F, hf, eq, t.trans tk, s.trans sk, c.trans ck⟩

/-- If no arbitrarily large maximal faces have a common limit, then
all three first-limit families are empty. -/
theorem empty_derivatives_of_empty_limits (hp : TracePresentation Set.univ K)
    (hx : largeLimits K = ∅) :
    tailLinks K = ∅ ∧ strongOmega K = ∅ ∧ cbOmega K = ∅ := by
  have cb : cbOmega K = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro s hs
    have h := cbOmega_presentation hp ⟨s, hs⟩
    obtain ⟨a, ha, _⟩ := exists_maximal_pattern ((tracePresentation_iff _ _).mp h).2.2.2.1 hs
    have mem := closure_maximal_subset_largeLimits hp (Or.inr (Or.inr rfl)) (subset_closure ha)
    rw [hx] at mem
    exact mem
  exact ⟨Set.eq_empty_of_subset_empty ((tailLinks_subset_cbOmega hp).trans cb.le),
    Set.eq_empty_of_subset_empty ((strongOmega_subset_cbOmega K).trans cb.le), cb⟩

/-- Necessary and sufficient conditions, including the empty large-limit
space. The only budget test on a family in the nonempty case concerns
the given downward closure of X. -/
theorem joint_limits_iff (S : Set ℕ) (w : ℕ → ℕ) (X : Set Branch)
    (L J P : Set (Set ℕ)) :
    (∃ K, GlobalBudget S K w ∧ largeLimits K = X ∧ tailLinks K = L ∧
      strongOmega K = J ∧ cbOmega K = P) ↔
      (X = ∅ ∧ L = ∅ ∧ J = ∅ ∧ P = ∅ ∧ S.Infinite ∧ Monotone w ∧ ∀ i, 0 < w i) ∨
      LimitsCompatible S w X L J P := by
  constructor
  · rintro ⟨K, h, rfl, rfl, rfl, rfl⟩
    rcases (largeLimits K).eq_empty_or_nonempty with he | hn
    · obtain ⟨hi, hp, hw, pos, _⟩ := (global_budget_iff _ _ _).mp h
      obtain ⟨t, d, c⟩ := empty_derivatives_of_empty_limits hp.univ he
      exact Or.inl ⟨he, t, d, c, hi, hw, pos⟩
    exact Or.inr (limitsCompatible_of_global h hn)
  · rintro (⟨rfl, rfl, rfl, rfl, hi, hw, pos⟩ | h)
    · exact global_budget_empty_limits hi hw pos
    exact h.realize

end InfiniteFamilies
