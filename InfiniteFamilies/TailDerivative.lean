import InfiniteFamilies.TailLink
import Mathlib.Topology.DerivedSet

/-!
Ordinary, strong, and uniform tail extensions. The ordinary derivative
requires arbitrarily late one-point extensions. The strong derivative
requires every sufficiently late one-point extension. A uniform tail
bound for each finite size gives membership in every finite iterate of
both. For a spreading family all three tests coincide at the first limit.
-/

namespace InfiniteFamilies

/-- Characteristic functions of members of K in the Cantor space. -/
def supportSpace (K : Set (Set ℕ)) : Set Branch := {b | {i | b i = true} ∈ K}

/-- The ordinary derivative on supports, expressed by one-point extensions. -/
def appendDerivative (K : Set (Set ℕ)) : Set (Set ℕ) :=
  {A | ∀ n : ℕ, ∃ i ≥ n, i ∉ A ∧ insert i A ∈ K}

/-- Strong derivative along the full set of natural numbers. On a family
of finite supports, the freshness requirement is automatic eventually. -/
def strongDerivative (K : Set (Set ℕ)) : Set (Set ℕ) :=
  {A | ∃ n : ℕ, ∀ i ≥ n, i ∉ A ∧ insert i A ∈ K}

/-- The first limit of the ordinary derivatives. -/
def cbOmega (K : Set (Set ℕ)) : Set (Set ℕ) := ⋂ n : ℕ, appendDerivative^[n] K

/-- The first limit of the strong derivatives. -/
def strongOmega (K : Set (Set ℕ)) : Set (Set ℕ) := ⋂ n : ℕ, strongDerivative^[n] K

/-- A finite set can be spread by moving its entries to the right while
preserving their strict order. Values outside the set are immaterial. -/
def Spreading (K : Set (Set ℕ)) : Prop :=
  ∀ s ∈ K, ∀ f : ℕ → ℕ, StrictMonoOn f s → (∀ i ∈ s, i ≤ f i) → f '' s ∈ K

variable {K : Set (Set ℕ)} {A : Set ℕ}

/-- In a closed hereditary family with finite supports, the topological
derived set on codes is exactly the one-point extension derivative. -/
theorem supportSpace_appendDerivative (fin : ∀ s ∈ K, s.Finite)
    (down : ∀ s ∈ K, ∀ t : Set ℕ, t ⊆ s → t ∈ K) (hc : IsClosed (supportSpace K)) :
    supportSpace (appendDerivative K) = derivedSet (supportSpace K) := by
  ext b
  let B := {i | b i = true}
  constructor
  · intro h
    rw [mem_derivedSet, accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt]
    apply closure_iff_finite_agreement.mpr
    intro D hD
    obtain ⟨m, hm⟩ := hD.exists_le
    obtain ⟨i, hi, fresh, face⟩ := h (m+1)
    refine ⟨(insert i B).boolIndicator, ⟨?_, ?_⟩, ?_⟩
    · change (insert i B).boolIndicator ⁻¹' {true} ∈ K
      rwa [Set.preimage_boolIndicator_true]
    · intro eq
      have val := (Set.mem_iff_boolIndicator (insert i B) i).mp (Set.mem_insert _ _)
      rw [Set.mem_singleton_iff] at eq
      rw [eq] at val
      exact fresh val
    · intro j hj
      have ne : j ≠ i := ne_of_lt ((hm j hj).trans_lt hi)
      exact Bool.eq_iff_iff.mpr (by rw [← Set.mem_iff_boolIndicator,
        Set.mem_insert_iff, or_iff_right ne]; rfl)
  · intro h n
    have hf : B.Finite := fin _ ((isClosed_iff_derivedSet_subset _).mp hc h)
    rw [mem_derivedSet, accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt] at h
    obtain ⟨a, ⟨ha, ne⟩, agree⟩ := closure_iff_finite_agreement.mp h _
      (hf.union (Set.finite_Iio n))
    have sub : B ⊆ {i | a i = true} := fun i hi => (agree i (Or.inl hi)).trans hi
    have diff : ¬ {i | a i = true} ⊆ B := by
      intro hs
      apply ne
      exact funext fun i => Bool.eq_iff_iff.mpr ⟨fun hi => hs hi, fun hi => sub hi⟩
    obtain ⟨i, hi, fresh⟩ := Set.not_subset.mp diff
    have late : n ≤ i := le_of_not_gt fun hlt => fresh ((agree i (Or.inr hlt)).symm.trans hi)
    exact ⟨i, late, fresh, down _ ha _ (Set.insert_subset hi sub)⟩

private theorem appendDerivative_properties (fin : ∀ s ∈ K, s.Finite)
    (down : ∀ s ∈ K, ∀ t : Set ℕ, t ⊆ s → t ∈ K) (hc : IsClosed (supportSpace K))
    (n : ℕ) :
    (∀ s ∈ appendDerivative^[n] K, s.Finite) ∧
    (∀ s ∈ appendDerivative^[n] K, ∀ t : Set ℕ, t ⊆ s → t ∈ appendDerivative^[n] K) ∧
    IsClosed (supportSpace (appendDerivative^[n] K)) ∧
    supportSpace (appendDerivative^[n] K) = derivedSet^[n] (supportSpace K) := by
  induction n with
  | zero => exact ⟨fin, down, hc, rfl⟩
  | succ n ih =>
    obtain ⟨hf, hd, closed, eq⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have step := supportSpace_appendDerivative hf hd closed
    refine ⟨?_, ?_, by rw [step]; exact isClosed_derivedSet _, by rw [step, eq]⟩
    · intro s hs
      obtain ⟨i, _, _, face⟩ := hs 0
      exact (hf _ face).subset (Set.subset_insert i s)
    · intro s hs t hsub m
      obtain ⟨i, hi, fresh, face⟩ := hs m
      exact ⟨i, hi, fun h => fresh (hsub h), hd _ face _ (Set.insert_subset_insert hsub)⟩

theorem supportSpace_appendDerivative_iterate (hp : TracePresentation Set.univ K) (n : ℕ) :
    supportSpace (appendDerivative^[n] K) = derivedSet^[n] (supportSpace K) := by
  obtain ⟨_, fin, down, hc, _⟩ := (tracePresentation_iff _ _).mp hp
  exact (appendDerivative_properties fin down hc n).2.2.2

theorem supportSpace_cbOmega (hp : TracePresentation Set.univ K) :
    supportSpace (cbOmega K) = ⋂ n : ℕ, derivedSet^[n] (supportSpace K) := by
  ext b
  simp only [← supportSpace_appendDerivative_iterate hp]
  simp only [supportSpace, cbOmega, Set.mem_ofPred_eq, Set.mem_iInter]

/-- A single bound for all tests of size at most k suffices for k
successive strong derivatives, even when the family is not spreading. -/
theorem mem_strongDerivative_of_tail (hf : A.Finite) {k : ℕ}
    (h : ∃ n : ℕ, ∀ t : Finset ℕ, t.card ≤ k →
      (∀ i ∈ t, n ≤ i) → A ∪ (t : Set ℕ) ∈ K) :
    A ∈ strongDerivative^[k] K := by
  induction k generalizing A with
  | zero =>
    obtain ⟨_, hn⟩ := h
    simpa using hn ∅ le_rfl (by simp)
  | succ k ih =>
    obtain ⟨n, hn⟩ := h
    obtain ⟨m, hm⟩ := hf.exists_le
    rw [Function.iterate_succ_apply']
    refine ⟨max n (m+1), fun i hi => ⟨fun ha => (hm i ha).not_gt (le_max_right _ _ |>.trans hi),
      ih (hf.insert i) ⟨n, fun t ht late => ?_⟩⟩⟩
    have face := hn (insert i t) ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ht))
      (fun j hj => (Finset.mem_insert.mp hj).elim
        (fun eq => eq.symm ▸ (le_max_left _ _).trans hi) (late j))
    rwa [Finset.coe_insert, Set.union_insert, ← Set.insert_union] at face

theorem tailLinks_subset_strongOmega (hp : TracePresentation Set.univ K) :
    tailLinks K ⊆ strongOmega K := by
  intro A h
  have fin := ((tracePresentation_iff _ _).mp hp).2.1 _ (tailLinks_subset _ h)
  exact Set.mem_iInter.mpr fun k => mem_strongDerivative_of_tail fin (h k)

theorem strongDerivative_iterate_subset (K : Set (Set ℕ)) (k : ℕ) :
    strongDerivative^[k] K ⊆ appendDerivative^[k] K := by
  induction k with
  | zero => exact Set.Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rintro s ⟨n, hn⟩ m
    obtain ⟨fresh, face⟩ := hn (max m n) (le_max_right _ _)
    exact ⟨_, le_max_left _ _, fresh, ih face⟩

theorem strongOmega_subset_cbOmega (K : Set (Set ℕ)) : strongOmega K ⊆ cbOmega K :=
  fun _ h => Set.mem_iInter.mpr fun k => strongDerivative_iterate_subset K k (Set.mem_iInter.mp h k)

theorem tailLinks_subset_cbOmega (hp : TracePresentation Set.univ K) :
    tailLinks K ⊆ cbOmega K :=
  (tailLinks_subset_strongOmega hp).trans (strongOmega_subset_cbOmega K)

/-- The cofinite extension criterion for the strong derivative along ℕ. -/
theorem mem_strongDerivative_iff_finite_exceptions (hf : A.Finite) :
    A ∈ strongDerivative K ↔ {i : ℕ | insert i A ∉ K}.Finite := by
  constructor
  · rintro ⟨n, hn⟩
    exact (Set.finite_Iio n).subset fun i hi => lt_of_not_ge fun h => hi (hn i h).2
  · intro he
    obtain ⟨m, hm⟩ := (hf.union he).exists_le
    exact ⟨m + 1, fun i hi => ⟨fun ha => (hm i (Or.inl ha)).not_gt hi,
      not_not.mp fun hn => (hm i (Or.inr hn)).not_gt hi⟩⟩

/-- Moving one entry through a gap preserves the order of all other entries. -/
private theorem spread_across_gap (hs : Spreading K) {i j : ℕ} (hij : i < j)
    {s : Set ℕ} (gap : ∀ a ∈ s, a < i ∨ j < a) (h : insert i s ∈ K) :
    insert j s ∈ K := by
  let f (a : ℕ) := if a = i then j else a
  have fixed (a : ℕ) (ha : a ∈ s) : f a = id a := by
    have := gap a ha
    simp [f, show a ≠ i by omega]
  have fi : f i = j := by simp [f]
  have mono : StrictMonoOn f (insert i s) := by
    intro x hx y hy hxy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact (lt_irrefl _ hxy).elim
    · rw [fi, fixed y hy, id_eq]
      exact (gap y hy).resolve_left (not_lt.mpr hxy.le)
    · rw [fi, fixed x hx, id_eq]
      exact hxy.trans hij
    · rw [fixed x hx, fixed y hy]
      exact hxy
  have face := hs _ h f mono (fun a _ => by unfold f; split <;> omega)
  rwa [Set.image_insert_eq, fi, Set.image_congr fixed, Set.image_id] at face

/-- For spreading hereditary families, k successive ordinary derivatives
give one common tail for all extensions of size at most k. At a successor
step, move the first new entry to the minimum of the requested extension. -/
private theorem uniform_tail_of_append (down : ∀ s ∈ K, ∀ t : Set ℕ, t ⊆ s → t ∈ K)
    (hs : Spreading K) {k : ℕ} (hf : A.Finite) (h : A ∈ appendDerivative^[k] K) :
    ∃ n : ℕ, ∀ t : Finset ℕ, t.card ≤ k →
      (∀ i ∈ t, n ≤ i) → A ∪ (t : Set ℕ) ∈ K := by
  induction k generalizing A with
  | zero =>
    refine ⟨0, fun t ht _ => ?_⟩
    have eq := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)
    simpa [eq] using h
  | succ k ih =>
    obtain ⟨m, hm⟩ := hf.exists_le
    rw [Function.iterate_succ_apply'] at h
    obtain ⟨i, hi, _, face⟩ := h (m + 1)
    obtain ⟨n, hn⟩ := ih (hf.insert i) face
    refine ⟨max n (i + 1), fun t ht late => ?_⟩
    by_cases hne : t.Nonempty
    · let j := t.min' hne
      have hj : j ∈ t := t.min'_mem hne
      have hij : i < j := (le_max_right _ _).trans (late j hj)
      have small : (t.erase j).card ≤ k :=
        Nat.le_of_lt_succ ((Finset.card_lt_card (Finset.erase_ssubset hj)).trans_le ht)
      have old := hn (t.erase j) small
        (fun a ha => (le_max_left _ _).trans (late a (Finset.mem_erase.mp ha).2))
      rw [Set.insert_union] at old
      have gap : ∀ a ∈ A ∪ (t.erase j : Set ℕ), a < i ∨ j < a := by
        rintro a (ha | ha)
        · exact Or.inl ((hm a ha).trans_lt hi)
        · obtain ⟨ne, mem⟩ := Finset.mem_erase.mp ha
          exact Or.inr (lt_of_le_of_ne (t.min'_le a mem) ne.symm)
      have new := spread_across_gap hs hij gap old
      rwa [← Set.union_insert, ← Finset.coe_insert, Finset.insert_erase hj] at new
    · have hiA : insert i A ∈ K := by simpa using hn ∅ (by simp) (by simp)
      simpa [Finset.not_nonempty_iff_eq_empty.mp hne] using down _ hiA _ (Set.subset_insert i A)

theorem mem_appendDerivative_iterate_iff_tail (hp : TracePresentation Set.univ K)
    (hs : Spreading K) (k : ℕ) :
    A ∈ appendDerivative^[k] K ↔ ∃ n : ℕ, ∀ t : Finset ℕ, t.card ≤ k →
      (∀ i ∈ t, n ≤ i) → A ∪ (t : Set ℕ) ∈ K := by
  obtain ⟨_, fin, down, hc, _⟩ := (tracePresentation_iff _ _).mp hp
  constructor
  · intro h
    exact uniform_tail_of_append down hs ((appendDerivative_properties fin down hc k).1 A h) h
  · intro h
    have ha : A ∈ K := by
      obtain ⟨_, hn⟩ := h
      simpa using hn ∅ (by simp) (by simp)
    exact strongDerivative_iterate_subset K k (mem_strongDerivative_of_tail (fin _ ha) h)

theorem tailLinks_eq_cbOmega (hp : TracePresentation Set.univ K) (hs : Spreading K) :
    tailLinks K = cbOmega K := by
  ext A
  exact (forall_congr' fun k => (mem_appendDerivative_iterate_iff_tail hp hs k).symm).trans
    Set.mem_iInter.symm

theorem strongOmega_eq_cbOmega (hp : TracePresentation Set.univ K) (hs : Spreading K) :
    strongOmega K = cbOmega K := by
  refine Set.Subset.antisymm (strongOmega_subset_cbOmega K) ?_
  rw [← tailLinks_eq_cbOmega hp hs]
  exact tailLinks_subset_strongOmega hp

theorem supportSpace_tailLinks (hp : TracePresentation Set.univ K) (hs : Spreading K) :
    supportSpace (tailLinks K) = ⋂ n : ℕ, derivedSet^[n] (supportSpace K) := by
  rw [tailLinks_eq_cbOmega hp hs, supportSpace_cbOmega hp]

end InfiniteFamilies
