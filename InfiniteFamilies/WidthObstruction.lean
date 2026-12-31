import InfiniteFamilies.Bounds
import InfiniteFamilies.Spectrum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
A finite transversal of the outside traces controls the global deletion width.
The certificate merge is the empty-side-clause case of negative hyper-resolution
(Jeavons and Petke, Local Consistency and SAT-Solvers, Definition 3).
-/

namespace InfiniteFamilies

variable {F : Branch → Set ℕ} {U : Set Branch} {z : Branch} {e : ℕ ↪ ℕ} {w : ℕ → ℕ}

/-- If allowing any one of the finitely many transversal labels gives a short
cover, deleting all of them together costs at most the sum of those widths. -/
theorem positiveCover_of_finite_transversal (hc : Continuous (code F)) (hu : IsClopen U)
    (I : Finset ℕ) (hit : ∀ y ∉ U, ∃ i ∈ I, e i ∈ F y) (D : Finset ℕ)
    (allow : ∀ i ∈ I, PositiveCover F U (D.erase (e i)) (w i)) :
    PositiveCover F U D (∑ i ∈ I, w i) := by
  apply (positiveCover_iff hc hu).mpr
  intro x hx
  have localCert (i : ℕ) (hi : i ∈ I) :
      ∃ t : Finset ℕ, t.card ≤ w i ∧ Disjoint t (D.erase (e i)) ∧ (t : Set ℕ) ⊆ F x ∧
        ∀ y, (t : Set ℕ) ⊆ F y → y ∈ U :=
    (positiveCover_iff hc hu).mp (allow i hi) x hx
  choose! t ht using localCert
  let a (i : ℕ) := (t i).erase (e i)
  refine ⟨I.biUnion a, Finset.card_biUnion_le.trans ?_, Finset.disjoint_left.mpr ?_, ?_, ?_⟩
  · exact Finset.sum_le_sum fun i hi => Finset.card_erase_le.trans (ht i hi).1
  · intro j hj hjD
    obtain ⟨i, hi, ha⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp ha
    exact Finset.disjoint_left.mp (ht i hi).2.1 hm (Finset.mem_erase.mpr ⟨hne, hjD⟩)
  · intro j hj
    obtain ⟨i, hi, ha⟩ := Finset.mem_biUnion.mp hj
    exact (ht i hi).2.2.1 (Finset.mem_erase.mp ha).2
  · intro y hy
    by_contra hny
    obtain ⟨i, hi, hei⟩ := hit y hny
    apply hny
    apply (ht i hi).2.2.2 y
    intro j hj
    by_cases h : j = e i
    · exact h.symm ▸ hei
    · exact hy (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_erase.mpr ⟨h, hj⟩⟩)

/-- Compactness extracts finitely many labels hitting every external trace.
Only the one-label release bounds are used, with no restrictions on the
relative order of their costs or on how a global cover is assembled. -/
theorem uniform_width_of_hit (hc : Continuous (code F)) (hu : IsClopen U)
    (hit : ∀ y ∉ U, ∃ i, e i ∈ F y)
    (allow : ∀ (D : Finset ℕ) i, PositiveCover F U (D.erase (e i)) (w i)) :
    ∃ I : Finset ℕ, (∀ y ∉ U, ∃ i ∈ I, e i ∈ F y) ∧
      ∀ D, PositiveCover F U D (∑ i ∈ I, w i) := by
  let V (i : ℕ) := {y | e i ∈ F y}
  have op (i : ℕ) : IsOpen (V i) := ((continuous_code_iff F).mp hc (e i)).isOpen
  have cover : Uᶜ ⊆ ⋃ i, V i := fun y hy => Set.mem_iUnion.mpr (hit y hy)
  obtain ⟨I, hI⟩ := hu.isOpen.isClosed_compl.isCompact.elim_finite_subcover V op cover
  have h (y : Branch) (hy : y ∉ U) : ∃ i ∈ I, e i ∈ F y := by
    obtain ⟨i, hi, him⟩ := Set.mem_iUnion₂.mp (hI hy)
    exact ⟨i, hi, him⟩
  exact ⟨I, h, fun D => positiveCover_of_finite_transversal hc hu I h D (fun i _ => allow D i)⟩

/-- A profile admitting a visible label at every outside point is bounded,
even when the distinguished enumeration omits some labels. -/
theorem bounded_of_hit (hc : Continuous (code F)) (hu : IsClopen U)
    (hit : ∀ y ∉ U, ∃ i, e i ∈ F y)
    (per : ∀ D k, PositiveCover F U D k ↔ ∃ i, e i ∉ D ∧ w i ≤ k)
    (rob : ∀ r k, RobustWidth F U r k ↔ w r ≤ k) :
    ∃ M, ∀ i, w i ≤ M := by
  obtain ⟨I, _, bound⟩ := uniform_width_of_hit (w := w) hc hu hit
    (fun D i => (per _ _).mpr ⟨i, Finset.notMem_erase _ _, le_rfl⟩)
  exact ⟨_, fun r => (rob r _).mp (fun D _ => bound D)⟩

/-- If the number of omitted center labels falls below every intersection
size, no outside point can hide its entire overlap among the omissions. -/
theorem bounded_of_few_omissions (hf : IsFamily Set.univ F) (hc : Continuous (code F))
    (hu : IsClopen U) (hz : z ∈ U) (hfin : (F z \ Set.range e).Finite)
    (hsmall : ∀ n ∈ spectrum F, (F z \ Set.range e).ncard < n)
    (per : ∀ D k, PositiveCover F U D k ↔ ∃ i, e i ∉ D ∧ w i ≤ k)
    (rob : ∀ r k, RobustWidth F U r k ↔ w r ≤ k) :
    ∃ M, ∀ i, w i ≤ M := by
  refine bounded_of_hit hc hu ?_ per rob
  intro y hy
  have ne : z ≠ y := fun eq => hy (eq ▸ hz)
  have lt := hsmall _ ⟨z, y, ne, hf.finiteInter z y ne, rfl⟩
  by_contra hn
  apply (not_le.mpr lt)
  refine Set.ncard_le_ncard ?_ hfin
  intro j hj
  refine ⟨hj.1, ?_⟩
  rintro ⟨i, rfl⟩
  exact hn ⟨i, hj.2⟩

/-- If zero is absent, the full per-deletion law forces the budget profile
to be bounded. Neither monotonicity nor the center's transversal law is needed. -/
theorem bounded_of_no_zero (hf : IsFamily Set.univ F) (hc : Continuous (code F))
    (hu : IsClopen U) (hz : z ∈ U) (he : F z = Set.range e) (h0 : 0 ∉ spectrum F)
    (per : ∀ D k, PositiveCover F U D k ↔ ∃ i, e i ∉ D ∧ w i ≤ k)
    (rob : ∀ r k, RobustWidth F U r k ↔ w r ≤ k) :
    ∃ M, ∀ i, w i ≤ M := by
  refine bounded_of_few_omissions hf hc hu hz ?_ ?_ per rob
  · rw [he, Set.sdiff_self]
    exact Set.finite_empty
  · intro n hn
    rw [he, Set.sdiff_self, Set.ncard_empty]
    exact Nat.pos_of_ne_zero fun eq => h0 (eq ▸ hn)

end InfiniteFamilies
