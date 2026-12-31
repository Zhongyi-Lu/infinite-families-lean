import InfiniteFamilies.Transversal
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
A transversal need only hit a cofinal family of large external traces for the
center's certificate law to force bounded width. No global law is required.
-/

namespace InfiniteFamilies

/-- If each sufficiently large outside trace extends to one meeting a
fixed finite set of enumerated labels, merge the center certificates and
adjoin N more labels. Small outside traces cannot contain this test. -/
theorem bounded_of_large_hits {F : Branch → Set ℕ} {U : Set Branch} {z : Branch}
    {e : ℕ ↪ ℕ} {w : ℕ → ℕ} (hf : IsFamily Set.univ F) (hz : z ∈ U)
    (I : Finset ℕ) (N : ℕ) (h : ∀ y ∉ U, N ≤ (F z ∩ F y).ncard →
      ∃ y' ∉ U, F z ∩ F y ⊆ F y' ∧ ∃ i ∈ I, e i ∈ F y')
    (hw : Monotone w)
    (hit : ∀ D k, Hits (certificateEdges F U z k) D ↔ ∀ i, w i ≤ k → e i ∈ D) :
    ∃ M, ∀ i, w i ≤ M := by
  let M := N + ∑ i ∈ I, w i
  have survives (D : Finset ℕ) : ¬ Hits (certificateEdges F U z M) D := by
    have localCert (i : ℕ) :
        ∃ t : Finset ℕ, t.card ≤ w i ∧ Disjoint t (D.erase (e i)) ∧ (t : Set ℕ) ⊆ F z ∧
          ∀ y, (t : Set ℕ) ⊆ F y → y ∈ U := by
      apply not_hits_minimalEdges_iff.mp
      intro hall
      exact Finset.notMem_erase _ _ ((hit (D.erase (e i)) (w i)).mp hall i le_rfl)
    choose t ht using localCert
    let a (i : ℕ) := (t i).erase (e i)
    obtain ⟨u, hu, hcard⟩ := ((hf.infinite z).sdiff D.finite_toSet).exists_subset_card_eq N
    apply not_hits_minimalEdges_iff.mpr
    refine ⟨u ∪ I.biUnion a, ?_, Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_left.mpr (fun _ hj => (hu hj).2), Finset.disjoint_left.mpr ?_⟩, ?_, ?_⟩
    · exact (Finset.card_union_le _ _).trans (Nat.add_le_add hcard.le
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ =>
          Finset.card_erase_le.trans (ht i).1)))
    · intro j hj hjD
      obtain ⟨i, _, ha⟩ := Finset.mem_biUnion.mp hj
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp ha
      exact Finset.disjoint_left.mp (ht i).2.1 hm (Finset.mem_erase.mpr ⟨hne, hjD⟩)
    · intro j hj
      rcases Finset.mem_union.mp hj with hj | hj
      · exact (hu hj).1
      obtain ⟨i, _, ha⟩ := Finset.mem_biUnion.mp hj
      exact (ht i).2.2.1 (Finset.mem_erase.mp ha).2
    · intro y hy
      by_contra hny
      have ne : z ≠ y := fun eq => hny (eq ▸ hz)
      have sub : (u : Set ℕ) ⊆ F z ∩ F y := fun _ hj =>
        ⟨(hu hj).1, hy (Finset.mem_union_left _ hj)⟩
      have large : N ≤ (F z ∩ F y).ncard := by
        rw [← hcard, ← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard sub (hf.finiteInter z y ne)
      obtain ⟨y', hny', hext, i, hi, hei⟩ := h y hny large
      apply hny'
      apply (ht i).2.2.2 y'
      intro j hj
      by_cases he : j = e i
      · exact he.symm ▸ hei
      · exact hext ⟨(ht i).2.2.1 hj, hy (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_erase.mpr ⟨he, hj⟩⟩))⟩
  refine ⟨M, fun n => le_of_not_gt fun hn => ?_⟩
  apply survives ((Finset.range n).image e)
  rw [hit]
  intro i hi
  have lt : i < n := lt_of_not_ge fun hni => hn.not_ge ((hw hni).trans hi)
  exact Finset.mem_image_of_mem e (Finset.mem_range.mpr lt)

end InfiniteFamilies
