import InfiniteFamilies.TailDerivative

/-!
Strict inclusions at the first limit. Two hereditary subfamilies of the
zero-based Schreier family separate uniform tail extensions, strong
derivatives, and ordinary derivatives. Neither example is spreading.
-/

namespace InfiniteFamilies

/-- Schreier sets containing no pair of consecutive labels. -/
def separatedSchreier : Set (Set ℕ) :=
  {s | s ∈ capacityFamily (fun i => i + 1) ∧ ∀ i ∈ s, i + 1 ∉ s}

/-- The restriction of the same family to the even labels. Derivatives
are still taken in the full ambient set of natural numbers. -/
def evenSchreier : Set (Set ℕ) :=
  {s | s ∈ capacityFamily (fun i => i + 1) ∧ ∀ i ∈ s, Even i}

variable {K : Set (Set ℕ)} {g : ℕ → ℕ}

/-- A hereditary restriction of a capacity family is closed because
the support of any limit is finite. -/
private theorem capacity_restriction (sub : K ⊆ capacityFamily g) (he : ∅ ∈ K)
    (down : ∀ s ∈ K, ∀ t : Set ℕ, t ⊆ s → t ∈ K) : TracePresentation Set.univ K := by
  obtain ⟨_, fin, _, closed⟩ := capacityFamily_properties g
  apply (tracePresentation_iff _ _).mpr
  refine ⟨he, fun s h => fin _ (sub h), down, isClosed_of_closure_subset ?_,
    fun _ _ => Set.mem_univ _⟩
  intro b hb
  have inc : supportSpace K ⊆ supportSpace (capacityFamily g) := fun _ h => sub h
  have face := closure_minimal inc closed hb
  obtain ⟨a, ha, agree⟩ := closure_iff_finite_agreement.mp hb _ (fin _ face)
  exact down _ ha _ (fun i hi => (agree i hi).trans hi)

theorem separatedSchreier_presentation : TracePresentation Set.univ separatedSchreier := by
  obtain ⟨he, _, down, _⟩ := capacityFamily_properties (fun i => i + 1)
  refine capacity_restriction (g := fun i => i + 1) (fun _ h => h.1) ⟨he, by simp⟩ ?_
  exact fun s hs t ht => ⟨down s hs.1 t ht, fun i hi h => hs.2 i (ht hi) (ht h)⟩

theorem evenSchreier_presentation : TracePresentation Set.univ evenSchreier := by
  obtain ⟨he, _, down, _⟩ := capacityFamily_properties (fun i => i + 1)
  refine capacity_restriction (g := fun i => i + 1) (fun _ h => h.1) ⟨he, by simp⟩ ?_
  exact fun s hs t ht => ⟨down s hs.1 t ht, fun i hi => hs.2 i (ht hi)⟩

/-- Each ordinary derivative consumes one unit of every retained
label's capacity. No monotonicity of g is needed. -/
theorem appendDerivative_capacity_bound (sub : K ⊆ capacityFamily g)
    (k : ℕ) (s : Finset ℕ) (h : (s : Set ℕ) ∈ appendDerivative^[k] K) :
    ∀ i ∈ s, s.card + k ≤ g i := by
  induction k generalizing s with
  | zero => exact (capacityFamily_finset _ s).mp (sub h)
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at h
    obtain ⟨j, _, fresh, face⟩ := h 0
    rw [← Finset.coe_insert] at face
    intro i hi
    have bound := ih _ face i (Finset.mem_insert_of_mem hi)
    rw [Finset.card_insert_of_notMem fresh] at bound
    omega

theorem cbOmega_subset_singleton_of_subset_capacityFamily (sub : K ⊆ capacityFamily g) :
    cbOmega K ⊆ {∅} := by
  intro A h
  have face : A ∈ K := Set.mem_iInter.mp h 0
  obtain ⟨s, rfl⟩ := ((capacityFamily_properties g).2.1 _ (sub face)).exists_finset_coe
  apply Set.eq_empty_of_forall_notMem
  intro i hi
  have := appendDerivative_capacity_bound sub (g i + 1) s (Set.mem_iInter.mp h _) i hi
  omega

private theorem slack_insert {s : Finset ℕ} {k i : ℕ}
    (slack : ∀ j ∈ s, s.card + (k + 1) ≤ j + 1) (late : s.card + k ≤ i) :
    ∀ j ∈ insert i s, (insert i s).card + k ≤ j + 1 := by
  have bound := Finset.card_insert_le i s
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl | h
  · omega
  · have := slack j h
    omega

/-- Once the first label leaves k places, each subsequent choice can
avoid adjacency by moving beyond the current largest label plus one. -/
private theorem separated_strong (k : ℕ) (s : Finset ℕ)
    (slack : ∀ j ∈ s, s.card + k ≤ j + 1) (sep : ∀ j ∈ s, j + 1 ∉ s) :
    (s : Set ℕ) ∈ strongDerivative^[k] separatedSchreier := by
  induction k generalizing s with
  | zero => exact ⟨(capacityFamily_finset _ _).mpr slack, sep⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨m, hm⟩ := s.finite_toSet.exists_le
    refine ⟨max (s.card + k) (m + 2), fun i hi => ?_⟩
    have large : m + 2 ≤ i := (le_max_right _ _).trans hi
    refine ⟨fun h => (hm i h).not_gt (by omega), ?_⟩
    rw [← Finset.coe_insert]
    apply ih _ (slack_insert slack ((le_max_left _ _).trans hi))
    intro j hj hj'
    rcases Finset.mem_insert.mp hj with rfl | h
    · rcases Finset.mem_insert.mp hj' with he | h'
      · omega
      · have := hm _ h'
        omega
    · rcases Finset.mem_insert.mp hj' with he | h'
      · have := hm _ h
        omega
      · exact sep j h h'

/-- Every tail has an adjacent pair, so a common threshold fails at size two. -/
theorem tailLinks_separatedSchreier : tailLinks separatedSchreier = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro A h
  obtain ⟨n, hn⟩ := h 2
  have face := hn {n, n+1} (by simp) (by simp)
  exact face.2 n (Or.inr (by simp)) (Or.inr (by simp))

theorem strongOmega_separatedSchreier : strongOmega separatedSchreier = {∅} := by
  refine Set.Subset.antisymm ((strongOmega_subset_cbOmega _).trans
    (cbOmega_subset_singleton_of_subset_capacityFamily (g := fun i => i + 1) (fun _ h => h.1)))
    (Set.singleton_subset_iff.mpr (Set.mem_iInter.mpr fun k => ?_))
  simpa using separated_strong k ∅ (by simp) (by simp)

theorem cbOmega_separatedSchreier : cbOmega separatedSchreier = {∅} := by
  refine Set.Subset.antisymm
    (cbOmega_subset_singleton_of_subset_capacityFamily (g := fun i => i + 1) (fun _ h => h.1)) ?_
  rw [← strongOmega_separatedSchreier]
  exact strongOmega_subset_cbOmega _

/-- An arbitrarily late even choice always exists, with no requirement
to accept all labels beyond one threshold. -/
private theorem even_append (k : ℕ) (s : Finset ℕ)
    (slack : ∀ j ∈ s, s.card + k ≤ j + 1) (even : ∀ j ∈ s, Even j) :
    (s : Set ℕ) ∈ appendDerivative^[k] evenSchreier := by
  induction k generalizing s with
  | zero => exact ⟨(capacityFamily_finset _ _).mpr slack, even⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨m, hm⟩ := s.finite_toSet.exists_le
    intro n
    let t := n + m + 1 + s.card + k
    refine ⟨t + t, by unfold t; omega, fun h => (hm _ h).not_gt (by unfold t; omega), ?_⟩
    rw [← Finset.coe_insert]
    apply ih _ (slack_insert slack (by unfold t; omega))
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | h
    · exact ⟨t, rfl⟩
    · exact even j h

theorem cbOmega_evenSchreier : cbOmega evenSchreier = {∅} := by
  refine Set.Subset.antisymm
    (cbOmega_subset_singleton_of_subset_capacityFamily (g := fun i => i + 1) (fun _ h => h.1))
    (Set.singleton_subset_iff.mpr (Set.mem_iInter.mpr fun k => ?_))
  simpa using even_append k ∅ (by simp) (by simp)

/-- An odd label in every tail rules out even one strong derivative. -/
theorem strongOmega_evenSchreier : strongOmega evenSchreier = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro A h
  have step : A ∈ strongDerivative evenSchreier := Set.mem_iInter.mp h 1
  obtain ⟨n, hn⟩ := step
  obtain ⟨j, hj⟩ := (hn (n + n + 1) (by omega)).2.2 _ (Set.mem_insert _ _)
  omega

theorem tailLinks_evenSchreier : tailLinks evenSchreier = ∅ :=
  Set.eq_empty_of_subset_empty ((tailLinks_subset_strongOmega evenSchreier_presentation).trans
    strongOmega_evenSchreier.subset)

theorem separatedSchreier_strict : tailLinks separatedSchreier ⊂ strongOmega separatedSchreier := by
  rw [tailLinks_separatedSchreier, strongOmega_separatedSchreier]
  simp

theorem evenSchreier_strict : strongOmega evenSchreier ⊂ cbOmega evenSchreier := by
  rw [strongOmega_evenSchreier, cbOmega_evenSchreier]
  simp

theorem not_spreading_separatedSchreier : ¬ Spreading separatedSchreier := by
  intro h
  exact separatedSchreier_strict.ne
    ((tailLinks_eq_cbOmega separatedSchreier_presentation h).trans
      (strongOmega_eq_cbOmega separatedSchreier_presentation h).symm)

theorem not_spreading_evenSchreier : ¬ Spreading evenSchreier := fun h =>
  evenSchreier_strict.ne (strongOmega_eq_cbOmega evenSchreier_presentation h)

end InfiniteFamilies
