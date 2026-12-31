import InfiniteFamilies.JointModel
import InfiniteFamilies.HitProfiles

/-! Tests omitting the forced labels of their size threshold are faces.
Compactness upgrades all such finite witnesses to a single finite face. -/

namespace InfiniteFamilies

variable {K : Set (Set ℕ)}

/-- A test disjoint from the mandatory labels at level k cannot succeed
at that level. The finite transversal hypothesis excludes the empty-edge case. -/
theorem mem_of_avoid_forced (hm : HitMeetClosed (failureEdges K))
    {k : ℕ} (fin : (forcedVertices (failureEdges K k)).Finite)
    {t : Finset ℕ} (hsize : t.card ≤ k)
    (ha : ∀ i ∈ t, i ∉ forcedVertices (failureEdges K k)) :
    (t : Set ℕ) ∈ K := by
  have hit : Hits (failureEdges K k) fin.toFinset :=
    (hits_iff_forced_of_meet (hm k) _).mpr (by rw [fin.coe_toFinset])
  by_contra bad
  apply (not_hits_minimalEdges_iff.mpr ⟨t, hsize, ?_, bad⟩) hit
  exact Finset.disjoint_left.mpr fun i hi h => ha i hi (fin.mem_toFinset.mp h)

/-- Every finite subset of the never-forced vertices belongs to K.
Matching the corresponding finite windows and using closedness yields all of them. -/
theorem unforcedVertices_mem (hp : TracePresentation Set.univ K)
    (hm : HitMeetClosed (failureEdges K)) :
    unforcedVertices (failureEdges K) ∈ K := by
  obtain ⟨h0, _, _, hc, _⟩ := (tracePresentation_iff _ _).mp hp
  let U := unforcedVertices (failureEdges K)
  have finite_face (s : Set ℕ) (fin : s.Finite) (sub : s ⊆ U) : s ∈ K := by
    rcases Set.eq_empty_or_nonempty s with h | ⟨i, hi⟩
    · exact h ▸ h0
    have fv : (forcedVertices (failureEdges K fin.toFinset.card)).Finite := by
      by_contra h
      exact sub hi _ (by rw [infinite_forcedVertices h]; exact Set.mem_univ _)
    have mem := mem_of_avoid_forced hm fv (t := fin.toFinset) le_rfl
      (fun j hj => sub (fin.mem_toFinset.mp hj) _)
    rwa [fin.coe_toFinset] at mem
  have lim : U.boolIndicator ∈ closure {b : Branch | {i | b i = true} ∈ K} := by
    apply closure_iff_finite_agreement.mpr
    intro D hD
    have hUD := finite_face (U ∩ D) (hD.inter_of_right U) Set.inter_subset_left
    refine ⟨(U ∩ D).boolIndicator, ?_, fun i hi => Bool.eq_iff_iff.mpr ?_⟩
    · change (U ∩ D).boolIndicator ⁻¹' {true} ∈ K
      rwa [Set.preimage_boolIndicator_true]
    · rw [← Set.mem_iff_boolIndicator, ← Set.mem_iff_boolIndicator, Set.mem_inter_iff,
        and_iff_left hi]
  rw [hc.closure_eq] at lim
  change U.boolIndicator ⁻¹' {true} ∈ K at lim
  rwa [Set.preimage_boolIndicator_true] at lim

theorem unforcedVertices_finite (hp : TracePresentation Set.univ K)
    (hm : HitMeetClosed (failureEdges K)) :
    (unforcedVertices (failureEdges K)).Finite :=
  ((tracePresentation_iff _ _).mp hp).2.1 _ (unforcedVertices_mem hp hm)

end InfiniteFamilies
