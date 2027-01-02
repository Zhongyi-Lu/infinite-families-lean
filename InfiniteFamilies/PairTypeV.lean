import InfiniteFamilies.PairDualGap

/-! Simultaneous near-isometric realizations with property (V) in the real dual formulation. For the norming-set criterion see De Bernardi, arXiv:2303.10023, Lemma 2.11. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

open ColorStars

theorem typeV_spectrum (α η : ℝ) (l : 0 ≤ α) (u : α ≤ 1) (e : 0 < η) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V),
      CompleteSpace V ∧ TopologicalSpace.SeparableSpace V ∧ NearCZero V η ∧
      Polyhedral V ∧ DualGap V ∧ Profile V α ∧ ExtremeGeometry V η ∧ Regularity V := by
  let c := min (1/2:ℝ) (η/4)
  have p : 0 < c := lt_min (by norm_num) (by positivity)
  have h : c ≤ 1/2 := min_le_left _ _
  have q : c < 1 := by linarith
  have w : c ≤ η/4 := min_le_right _ _
  have d : (1+c)*(1+c) < 1+η := by nlinarith
  obtain ⟨n,f⟩ := late_floor α c p q
  let S := colorModel α c p q n
  have a : Radius S.cover α := quota_radius α l u
  have v : Spare S := color_spare α c p q n
  have r : max (1/2) (1-η) ≤ 1-S.c := by
    change max (1/2) (1-η) ≤ 1-c
    exact max_le (by linarith) (by linarith)
  exact ⟨X S,inferInstance,inferInstance,complete f,separable S,distortion f d,
    polyhedral S,dual_gap S,ordered_profile a,
    ⟨countable_atoms S,infinite_atoms S,fun _ => weak_closed,
      fun _ b _ k m => r.trans (separated b k m)⟩,
    ⟨finite_evaluations S,segment_exists S,
      ⟨fun _ => attained_above_half,fun _ => half_sharp v,clipped S⟩,
      sphere_continuous S,fun _ => sphere_attained,fun _ => misses_iff⟩⟩

end
end InfiniteFamilies.Coordinate.OrderedPairs
