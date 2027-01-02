import InfiniteFamilies

/-!
Run `lake env lean MainResults.lean` to print the types.
-/

open InfiniteFamilies

-- Bounded sequences over an arbitrary nontrivial real normed space with an extreme point.
#check Coordinate.SequenceHull.worst_directions
#check Coordinate.SequenceHull.sequence_criterion

-- One space for each prescribed sequence inradius and distortion bound.
#check Coordinate.OrderedPairs.typeV_spectrum
#check Coordinate.SequenceHull.Profile
#check Coordinate.OrderedPairs.Regularity
#check Coordinate.OrderedPairs.segment_continuity
#check Coordinate.OrderedPairs.approximate_of_gap

-- Question 6.1. The same functional witnesses all three failures.
#check Coordinate.StarBoundary.center_norm
#check Coordinate.StarBoundary.distance_one
#check Coordinate.StarBoundary.question_6_1
#check Coordinate.StarBoundary.no_extreme_component
#check Coordinate.StarBoundary.lambda_failure

-- Question 6.2. All assertions hold for one compact family.
#check Coordinate.LocalPrimal.counterexample
#check Coordinate.History.embedding_bounds

-- Which sizes does the infinite block star force?
#check blockStar_spectrum_iff
#check tripleStar_repair

-- Which spectra are compatible with a fixed family of failed tests?
#check failed_tests_spectrum_iff
#check mem_forcedSizes_iff_delta
#check outsidePatterns_iff

-- What changes when one prescribes costs for individual deletions?
#check spectrum_robust_width_iff
#check spectrum_width_profile_iff
#check positive_spectrum_one_omission
#check exact_omissions_iff
#check joint_permutation_iff
#check missingPair_no_joint
#check twoThenThree_full_order
#check exists_single_unforced_obstruction
#check global_budget_iff
#check global_budget_outside_iff

-- How do the three extension operators differ?
#check tailLinks_eq_cbOmega
#check separatedSchreier_strict
#check evenSchreier_strict
#check strongDerivative_union_contrast
#check strongOmega_union
#check large_maximal_closure_iff_strict_delta

-- Main result 1. Can one model realize all six prescribed data?
#print LimitsCompatible
#check joint_limits_iff
#check minimal_joint_example_iff
#check LimitsCompatible.changeChoices
#check LimitsCompatible.isClosed_choices_iff_least
#check polishSpace_choices
#check interior_compact_choices

-- Local costs, including main result 2 on bounded extensions.
#check LimitsCompatible.local_isGLB
#check LimitsCompatible.minimal_local_iff
#print BoundedLift
#check boundedLift_iff
#check bounded_extension_limits
#check BoundedLift.realize
#check LimitsCompatible.local_iff_of_empty_tail
#check localChoices_empty_iff
#check localChoice_unbounded_iff
#check LimitsCompatible.interpolate_prefix
#check LimitsCompatible.closure_localChoices

-- Main result 3. How large must new faces be at a prescribed local cost?
#print UniformSpectrumExtension
#print spectrumExtensionLevel
#print spectrumExtensionBound
#check uniformSpectrumExtension_iff

-- Main result 4. What is the optimal uniform norm comparison factor?
#print SpectrumNormBound
#check spectrumNormBound_iff

-- Main result 5. A single weight on a cover of finite sets need not suffice.
#print Coordinate.AnalyticPIdeal
#print Coordinate.NonpathologicalP
#print Coordinate.Packets.SingleWeight
#print Coordinate.Crossing.harmonicBlock
#check Coordinate.Crossing.harmonic_counterexample
#check Coordinate.problem_4_3

-- Main result 6. When does the intersection have a coordinate representation?
#print Coordinate.ByNoCopy
#check Coordinate.Crossing.crossing_iff_lower_bound
#check Coordinate.Packets.SingleWeight.represent

-- The constant curve 1 can be matched for any finite number of budgets,
-- but never for all budgets by a single model with these same six data.
example :
    let costs := localChoices Set.univ (fun r => r + 1) {fun _ => false} {∅} {∅} {∅}
    (∀ n : ℕ, ∃ q ∈ costs, ∀ i ≤ n, q i = 1) ∧ (fun _ => 1) ∉ costs := by
  let X : Set Branch := {fun _ => false}
  have compatible : LimitsCompatible Set.univ (fun r => r + 1) X {∅} {∅} {∅} := by
    have model := (minimal_joint_example_iff Set.univ (fun r => r + 1) {∅} {∅}
      (Set.Subset.refl _) (Set.Subset.refl _)).mpr
      ⟨Set.infinite_univ, Set.mem_univ _, fun _ _ h => Nat.succ_le_succ h,
       Nat.succ_pos, fun _ ⟨M, h⟩ => Nat.not_succ_le_self M (h M), fun _ => ⟨1, le_rfl⟩⟩
    exact ((joint_limits_iff _ _ _ _ _ _).mp model).resolve_left
      (fun h => (Set.singleton_nonempty _).ne_empty h.1)
  have low := (minimal_joint_example_iff Set.univ (fun _ => 1) ∅ ∅
    (Set.Subset.refl _) (Set.empty_subset _)).mpr
    ⟨Set.infinite_univ, Set.mem_univ _, monotone_const, fun _ => Nat.zero_lt_one,
     fun h => (Set.not_nonempty_empty h).elim, fun h => (Set.not_nonempty_empty h).elim⟩
  have base := ((joint_limits_iff _ _ _ _ _ _).mp low).resolve_left
    (fun h => (Set.singleton_nonempty _).ne_empty h.1)
  obtain ⟨_, _, _, _, v, hv, le⟩ := (global_budget_iff _ _ _).mp base.2.2.2.1
  constructor
  · exact compatible.interpolate_prefix (u := fun _ => 1) hv monotone_const le
      (fun r => Nat.succ_pos r)
  · intro h
    exact (localChoice_unbounded_iff h).mpr (Set.singleton_nonempty _) ⟨1, fun _ => le_rfl⟩
