import InfiniteFamilies.Bounds
import InfiniteFamilies.Trace

/-! Positive certificates as hyperedges and finite deletions as candidate transversals. -/

namespace InfiniteFamilies

/-- Keep the inclusion-minimal witnesses of `P` whose sizes are at most `k`. -/
def minimalEdges (P : Finset ℕ → Prop) (k : ℕ) : Set (Finset ℕ) :=
  {t | t.card ≤ k ∧ P t ∧ ∀ s ⊂ t, ¬ P s}

/-- A finite transversal meets every edge. The empty hypergraph is hit by every
deletion, while a hypergraph with the empty edge has no transversal. -/
def Hits (H : Set (Finset ℕ)) (D : Finset ℕ) : Prop :=
  ∀ t ∈ H, ¬ Disjoint t D

/-- Shrinking a surviving witness to a minimal one preserves its size bound. -/
theorem not_hits_minimalEdges_iff {P : Finset ℕ → Prop} {k : ℕ} {D : Finset ℕ} :
    ¬ Hits (minimalEdges P k) D ↔ ∃ t : Finset ℕ, t.card ≤ k ∧ Disjoint t D ∧ P t := by
  classical
  constructor
  · intro h
    by_contra hn
    exact h fun t ht hd => hn ⟨t, ht.1, hd, ht.2.1⟩
  · rintro ⟨t, ht, hd, hp⟩ h
    have ex : (t.powerset.filter P).Nonempty :=
      ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl t), hp⟩⟩
    obtain ⟨s, hs, hmin⟩ := Finset.exists_minimal ex
    obtain ⟨hst, hps⟩ := Finset.mem_filter.mp hs
    have sub := Finset.mem_powerset.mp hst
    refine h s ⟨(Finset.card_le_card sub).trans ht, hps, ?_⟩ (hd.mono_left sub)
    intro u hu hpu
    exact hu.2 (hmin (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hu.1.trans sub), hpu⟩) hu.1)

/-- The size-truncated hypergraph of minimal positive certificates at `x`. -/
def certificateEdges (F : Branch → Set ℕ) (U : Set Branch) (x : Branch) (k : ℕ) :
    Set (Finset ℕ) :=
  minimalEdges (fun t => (t : Set ℕ) ⊆ F x ∧ ∀ y, (t : Set ℕ) ⊆ F y → y ∈ U) k

variable {F : Branch → Set ℕ} {U : Set Branch} {D : Finset ℕ} {r k : ℕ}

/-- For a fixed deletion, every point of the clopen must retain a short certificate. -/
theorem positiveCover_iff_no_transversal (hc : Continuous (code F)) (hu : IsClopen U) :
    PositiveCover F U D k ↔ ∀ x ∈ U, ¬ Hits (certificateEdges F U x k) D := by
  simp only [certificateEdges, not_hits_minimalEdges_iff, positiveCover_iff hc hu]

/-- Every local transversal number must exceed `r`. This includes hypergraphs
with no finite transversal. -/
theorem robustWidth_iff_no_transversal (hc : Continuous (code F)) (hu : IsClopen U) :
    RobustWidth F U r k ↔
      ∀ x ∈ U, ∀ D : Finset ℕ, D.card ≤ r → ¬ Hits (certificateEdges F U x k) D :=
  ⟨fun hw x hx D hD => (positiveCover_iff_no_transversal hc hu).mp (hw D hD) x hx,
   fun h D hD => (positiveCover_iff_no_transversal hc hu).mpr fun x hx => h x hx D hD⟩

/-- A single point controls every concrete deletion and width exactly when
its finite transversals include those of every other point, at each width. -/
theorem controls_all_deletions_iff (hc : Continuous (code F)) (hu : IsClopen U)
    {x : Branch} (hx : x ∈ U) :
    (∀ D k, PositiveCover F U D k ↔ ¬ Hits (certificateEdges F U x k) D) ↔
      ∀ y ∈ U, ∀ k D, Hits (certificateEdges F U y k) D → Hits (certificateEdges F U x k) D := by
  constructor
  · intro h y hy k D hd
    by_contra hn
    exact (positiveCover_iff_no_transversal hc hu).mp ((h D k).mpr hn) y hy hd
  · intro h D k
    rw [positiveCover_iff_no_transversal hc hu]
    exact ⟨fun hs => hs x hx, fun hn y hy hd => hn (h y hy k D hd)⟩

/-- For budgets alone, a transversal at another point can be replaced by any
transversal at the controlling point of no greater size. -/
theorem controls_all_budgets_iff (hc : Continuous (code F)) (hu : IsClopen U)
    {x : Branch} (hx : x ∈ U) :
    (∀ r k, RobustWidth F U r k ↔
      ∀ D : Finset ℕ, D.card ≤ r → ¬ Hits (certificateEdges F U x k) D) ↔
      ∀ y ∈ U, ∀ k D, Hits (certificateEdges F U y k) D →
        ∃ E : Finset ℕ, E.card ≤ D.card ∧ Hits (certificateEdges F U x k) E := by
  constructor
  · intro h y hy k D hd
    by_contra hn
    have hw := (h D.card k).mpr fun E he hh => hn ⟨E, he, hh⟩
    exact (robustWidth_iff_no_transversal hc hu).mp hw y hy D le_rfl hd
  · intro h r k
    rw [robustWidth_iff_no_transversal hc hu]
    refine ⟨fun hs => hs x hx, fun hn y hy D hd hh => ?_⟩
    obtain ⟨E, he, hE⟩ := h y hy k D hh
    exact hn E (he.trans hd) hE

/-- The minimal nonfaces of a monotone capacity family have size exactly one
above the capacity at their least element. -/
theorem mem_capacity_edges_iff {g : ℕ → ℕ} (hg : Monotone g) {t : Finset ℕ} :
    t ∈ minimalEdges (fun s => (s : Set ℕ) ∉ capacityFamily g) k ↔
      t.card ≤ k ∧ ∃ i ∈ t, (∀ j ∈ t, i ≤ j) ∧ t.card = g i + 1 := by
  constructor
  · rintro ⟨ht, hbad, hmin⟩
    have hn : t.Nonempty := Finset.ne_empty_iff_nonempty.mp fun he =>
      hbad (by rw [he, Finset.coe_empty]; exact (capacityFamily_properties g).1)
    let i := t.min' hn
    have hi : i ∈ t := t.min'_mem hn
    have hle : ∀ j ∈ t, i ≤ j := fun j hj => t.min'_le j hj
    have hgt : g i < t.card := lt_of_not_ge fun hc =>
      hbad ((capacityFamily_finset g t).mpr fun j hj => hc.trans (hg (hle j hj)))
    refine ⟨ht, i, hi, hle, le_antisymm ?_ hgt⟩
    by_contra! hbig
    obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne (show 1 < t.card by omega) i
    have hs := (capacityFamily_finset g _).mp (not_not.mp (hmin _ (Finset.erase_ssubset hj)))
      i (Finset.mem_erase.mpr ⟨hji.symm, hi⟩)
    rw [Finset.card_erase_of_mem hj] at hs
    omega
  · rintro ⟨ht, i, hi, hle, he⟩
    refine ⟨ht, fun h => ?_, fun s hs => not_not.mpr ((capacityFamily_finset g s).mpr ?_)⟩
    · exact Nat.not_succ_le_self _ (he ▸ (capacityFamily_finset g t).mp h i hi)
    · intro j hj
      exact (Nat.le_of_lt_succ ((Finset.card_lt_card hs).trans_eq he)).trans (hg (hle j (hs.1 hj)))

/-- A deletion hits all short minimal nonfaces exactly when it contains every
index of capacity below the cutoff. No monotonicity assumption is needed. -/
theorem hits_capacity_edges_iff {g : ℕ → ℕ} :
    Hits (minimalEdges (fun s => (s : Set ℕ) ∉ capacityFamily g) k) D ↔
      ∀ i, g i < k → i ∈ D := by
  constructor
  · intro hh i hi
    by_contra hD
    obtain ⟨s, hs, hcard⟩ :=
      (Set.infinite_univ.sdiff (D.finite_toSet.insert i)).exists_subset_card_eq (g i)
    have hi' : i ∉ s := fun h => (hs h).2 (Set.mem_insert _ _)
    have he : (insert i s).card = g i + 1 := by rw [Finset.card_insert_of_notMem hi', hcard]
    apply (not_hits_minimalEdges_iff.mpr ?_) hh
    refine ⟨insert i s, he.symm ▸ hi, Finset.disjoint_left.mpr ?_, fun hb => ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact hD
      · exact fun hd => (hs h).2 (Set.mem_insert_of_mem _ hd)
    · have hle := (capacityFamily_finset g _).mp hb i (Finset.mem_insert_self _ _)
      exact Nat.not_succ_le_self _ (he ▸ hle)
  · intro h t ht hd
    apply ht.2.1
    apply (capacityFamily_finset g t).mpr
    exact fun i hi => le_of_not_gt fun hlt =>
      Finset.disjoint_left.mp hd hi (h i (hlt.trans_le ht.1))

end InfiniteFamilies
