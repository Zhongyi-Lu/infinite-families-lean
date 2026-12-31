import InfiniteFamilies.StrongForced
import InfiniteFamilies.CbForced

/-!
Failure of forced-size preservation at every positive finite strong order.

Two anchors, 0 and 1, are available. A petal has at most n other labels,
all at least 2. At full size n, at least one label must have the parity
of the chosen anchor. The union allows every unanchored petal but an
adversary can insist on n fresh labels of the opposite parity.
-/

namespace InfiniteFamilies

/-- One anchored family, with all subsets of each permitted petal. -/
def parityFan (n p : ℕ) : Set (Set ℕ) :=
  {s | ∃ t : Finset ℕ, t.card ≤ n ∧ (∀ i ∈ t, 2 ≤ i) ∧
    (t.card = n → ∃ i ∈ t, i % 2 = p) ∧ s ⊆ insert p (t : Set ℕ)}

/-- For n = 1 this is a pair of disjoint infinite stars with their faces. -/
def twinFan (n : ℕ) : Set (Set ℕ) := {s | ∃ p < 2, s ∈ parityFan n p}

variable {n p : ℕ} {K : Set (Set ℕ)} {A : Set ℕ}

theorem parityFan_down (n p : ℕ) :
    ∀ s ∈ parityFan n p, ∀ a : Set ℕ, a ⊆ s → a ∈ parityFan n p := by
  rintro s ⟨t, ht, late, parity, incl⟩ a ha
  exact ⟨t, ht, late, parity, ha.trans incl⟩

theorem twinFan_presentation (hn : 0 < n) : TracePresentation Set.univ (twinFan n) := by
  have sub : twinFan n ⊆ capacityFamily (fun _ => n+1) := by
    rintro s ⟨p, _, t, ht, _, _, incl⟩ u hu i _
    have le := Set.ncard_le_ncard (hu.trans incl) (t.finite_toSet.insert p)
    rw [Set.ncard_coe_finset] at le
    have size := Set.ncard_insert_le p (t : Set ℕ)
    rw [Set.ncard_coe_finset] at size
    exact le.trans (size.trans (Nat.succ_le_succ ht))
  obtain ⟨_, fin, _, closed⟩ := capacityFamily_properties (fun _ => n+1)
  have down : ∀ s ∈ twinFan n, ∀ a : Set ℕ, a ⊆ s → a ∈ twinFan n := by
    rintro s ⟨p, hp, face⟩ a ha
    exact ⟨p, hp, parityFan_down n p s face a ha⟩
  apply (tracePresentation_iff _ _).mpr
  refine ⟨⟨0, by decide, ∅, by simp, by simp, by simp [hn.ne], Set.empty_subset _⟩,
    fun s hs => fin _ (sub hs), down, isClosed_of_closure_subset ?_, fun _ _ => Set.mem_univ _⟩
  intro b hb
  have inc : supportSpace (twinFan n) ⊆ supportSpace (capacityFamily (fun _ => n+1)) :=
    fun _ h => sub h
  have face := closure_minimal inc closed hb
  obtain ⟨a, ha, agree⟩ := closure_iff_finite_agreement.mp hb _ (fin _ face)
  exact down _ ha _ (fun i hi => (agree i hi).trans hi)

/-- Every maximal face has an anchor. A fixed two-coordinate window
therefore separates the empty support from the closure of maximal faces. -/
theorem zero_notMem_forcedSizes_twinFan (n : ℕ) : 0 ∉ forcedSizes (twinFan n) := by
  rintro ⟨b, hb, fin, size⟩
  have empty := (Set.ncard_eq_zero fin).mp size
  obtain ⟨a, ⟨⟨p, hp, t, ht, late, parity, incl⟩, maximal⟩, agree⟩ :=
    closure_iff_finite_agreement.mp hb _ (Set.finite_Iio 2)
  have mem : insert p (t : Set ℕ) ∈ twinFan n :=
    ⟨p, hp, t, ht, late, parity, Set.Subset.rfl⟩
  have h : a p = true := maximal _ mem incl (Set.mem_insert _ _)
  have hit : p ∈ {i | b i = true} := (agree p hp).symm.trans h
  rw [empty] at hit
  exact Set.notMem_empty p hit

/-- Strong rank n permits the choice of n fresh labels of any one parity. -/
private theorem strong_parity_trial (hp : p < 2) (h : A ∈ strongDerivative^[n] K) :
    ∃ t : Finset ℕ, t.card = n ∧ (∀ i ∈ t, 2 ≤ i ∧ i % 2 = p ∧ i ∉ A) ∧
      A ∪ (t : Set ℕ) ∈ K := by
  induction n generalizing A with
  | zero => exact ⟨∅, rfl, by simp, by simpa using h⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    obtain ⟨m, hm⟩ := h
    let i := 2 * m + 2 + p
    obtain ⟨fresh, face⟩ := hm i (by unfold i; omega)
    obtain ⟨t, ht, ht', ext⟩ := ih face
    have ne : i ∉ t := fun hi => (ht' i hi).2.2 (Set.mem_insert _ _)
    refine ⟨insert i t, by rw [Finset.card_insert_of_notMem ne, ht], ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨by unfold i; omega, by unfold i; omega, fresh⟩
      · obtain ⟨le, eq, miss⟩ := ht' j hj
        exact ⟨le, eq, fun h => miss (Set.mem_insert_of_mem _ h)⟩
    · rwa [Finset.coe_insert, Set.union_insert, ← Set.insert_union]

private theorem parity_trial_fan {a : ℕ} {t : Finset ℕ} (ht : t.card = n)
    (trial : ∀ i ∈ t, 2 ≤ i ∧ i % 2 = p ∧ i ∉ A)
    (ha : a < 2) (face : A ∪ (t : Set ℕ) ∈ parityFan n a) :
    a = p ∧ A ⊆ {p} := by
  obtain ⟨u, hu, _, parity, incl⟩ := face
  have sub : t ⊆ u := by
    intro i hi
    rcases incl (Or.inr hi) with eq | hit
    · have := (trial i hi).1
      omega
    · exact hit
  have eq := Finset.eq_of_subset_of_card_le sub (hu.trans ht.ge)
  subst u
  obtain ⟨i, hi, hia⟩ := parity ht
  have anchor : a = p := hia.symm.trans (trial i hi).2.1
  refine ⟨anchor, fun q hq => ?_⟩
  rcases incl (Or.inl hq) with rfl | hit
  · exact anchor
  · exact ((trial q hit).2.2 hq).elim

private theorem parity_trial_forces_anchor (hp : p < 2) {q : ℕ}
    (h : A ∈ strongDerivative^[n] (twinFan n)) (hq : q ∈ A) : q = p := by
  obtain ⟨t, ht, trial, _, ha, face⟩ := strong_parity_trial hp h
  exact (parity_trial_fan ht trial ha face).2 hq

/-- The opposite parity defeats each component separately. -/
theorem strongDerivative_parityFan (n : ℕ) (hp : p < 2) :
    strongDerivative^[n] (parityFan n p) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro A h
  obtain ⟨t, ht, trial, face⟩ := strong_parity_trial (p := 1 - p) (by omega) h
  have eq := (parity_trial_fan ht trial hp face).1
  omega

/-- Every unanchored petal is available. After n strong steps no
nonempty support can remain, since both parity choices are legal. -/
theorem strongDerivative_twinFan (hn : 0 < n) :
    strongDerivative^[n] (twinFan n) = {∅} := by
  ext A
  constructor
  · intro h
    apply Set.eq_empty_of_forall_notMem
    intro q hq
    exact zero_ne_one ((parity_trial_forces_anchor (p := 0) (by decide) h hq).symm.trans
      (parity_trial_forces_anchor (p := 1) (by decide) h hq))
  · rintro rfl
    apply mem_strongDerivative_of_tail Set.finite_empty
    refine ⟨2, fun t ht late => ?_⟩
    rw [Set.empty_union]
    by_cases h : t.card = n
    · obtain ⟨i, hi⟩ := Finset.card_pos.mp (hn.trans_eq h.symm)
      exact ⟨i % 2, Nat.mod_lt _ (by decide), t, ht, late, fun _ => ⟨i, hi, rfl⟩,
        Set.subset_insert _ _⟩
    · exact ⟨0, by decide, t, ht, late, fun he => (h he).elim, Set.subset_insert _ _⟩

/-- Binary union fails at each positive finite order and holds at ω. -/
theorem strongDerivative_union_contrast (hn : 0 < n) :
    strongDerivative^[n] (parityFan n 0 ∪ parityFan n 1) ≠
      strongDerivative^[n] (parityFan n 0) ∪ strongDerivative^[n] (parityFan n 1) ∧
    strongOmega (parityFan n 0 ∪ parityFan n 1) =
      strongOmega (parityFan n 0) ∪ strongOmega (parityFan n 1) := by
  refine ⟨?_, strongOmega_union (parityFan_down _ _) (parityFan_down _ _)⟩
  have eq : parityFan n 0 ∪ parityFan n 1 = twinFan n := by
    ext s
    constructor
    · rintro (h | h)
      · exact ⟨0, by decide, h⟩
      · exact ⟨1, by decide, h⟩
    · rintro ⟨p, hp, h⟩
      rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
      · exact Or.inl h
      · exact Or.inr h
  rw [eq, strongDerivative_twinFan hn, strongDerivative_parityFan n (by decide : 0 < 2),
    strongDerivative_parityFan n (by decide : 1 < 2), Set.union_empty]
  exact (Set.singleton_nonempty _).ne_empty

/-- At every positive finite order, the ordinary derivative preserves
the forced-size inclusion whereas the strong derivative can force zero
for the first time. This contrasts with strong limit order ω. -/
theorem finite_strong_obstruction (hn : 0 < n) :
    TracePresentation Set.univ (twinFan n) ∧
    (∀ k : ℕ, forcedSizes (appendDerivative^[k] (twinFan n)) ⊆ forcedSizes (twinFan n)) ∧
    0 ∈ forcedSizes (strongDerivative^[n] (twinFan n)) ∧
    0 ∉ forcedSizes (twinFan n) ∧
    forcedSizes (strongOmega (twinFan n)) ⊆ forcedSizes (twinFan n) := by
  have hp := twinFan_presentation hn
  refine ⟨hp, forcedSizes_appendDerivative_subset hp, ?_, zero_notMem_forcedSizes_twinFan n,
    forcedSizes_strongOmega_subset hp⟩
  rw [strongDerivative_twinFan hn]
  let b : Branch := fun _ => false
  have empty : {i | b i = true} = (∅ : Set ℕ) := by simp [b]
  have max : b ∈ maximalPatterns {∅} := by
    unfold maximalPatterns
    simp
  exact ⟨b, subset_closure max, by rw [empty]; exact Set.finite_empty, by rw [empty, Set.ncard_empty]⟩

end InfiniteFamilies
