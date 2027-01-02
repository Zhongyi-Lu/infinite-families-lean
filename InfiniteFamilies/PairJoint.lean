import InfiniteFamilies.PairSeparation

/-! One factor simultaneously controls the sequence inradius, the extreme set, and the regularity of the extreme coefficient. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem infinite_atoms (S : Model) : (atoms (X S)).Infinite := by
  obtain ⟨f,b⟩ := has_extreme S
  let g (i : ℕ) := peak S (S.start+i) f
  have d (i j : ℕ) (h : i < j) : g i ≠ g j := by
    intro p
    have e : 1 ≤ dist (g j) (g i) := apart_layers b f (by omega) (by omega)
    rw [p,dist_self] at e
    norm_num at e
  have h : Function.Injective g := by
    intro i j e
    rcases lt_trichotomy i j with w|w|w
    · exact (d i j w e).elim
    · exact w
    exact (d j i w e.symm).elim
  exact (Set.infinite_range_of_injective h).mono (by
    rintro _ ⟨i,rfl⟩
    exact peak_extreme b (by omega : S.start ≤ S.start+i))

theorem segment_continuity (m : FiniteEvaluations V) (h : RadialSegment V) :
    ∃ v e : V, e ∈ atoms V ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      let x := t • e + (1-t) • v
      ‖x‖ = 1 ∧ coefficient x = t ∧
      (ContinuousWithinAt coefficient (Metric.closedBall (0:V) 1) x ↔ 1/3 ≤ t) := by
  obtain ⟨v,e,_,_,b,d⟩ := h
  refine ⟨v,e,b,fun t p q => ?_⟩
  obtain ⟨r,w,_,l,_⟩ := d t p q
  refine ⟨r,w,?_⟩
  rw [radial_criterion m r.le,w]
  constructor
  · intro h
    have z := tendsto_nhds_unique l h
    linarith [show (1-t)/2 ≤ t from (le_max_right _ _).trans z.le]
  intro a
  rwa [max_eq_left (by linarith : (1-t)/2 ≤ t)] at l

def Regularity (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  FiniteEvaluations V ∧ RadialSegment V ∧ SharpHalf V ∧
  ContinuousOn coefficient (Metric.sphere (0:V) 1) ∧
  (∀ x : V, ‖x‖ = 1 → Admits x (coefficient x)) ∧
  (∀ x : V, ‖x‖ ≤ 1 → (Misses x ↔ ¬ HasWeight x))

def ExtremeGeometry (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (η : ℝ) :=
  (atoms V).Countable ∧ (atoms V).Infinite ∧
  (∀ E ⊆ atoms V, IsClosed (toWeakSpace ℝ V '' E)) ∧
  ∀ x ∈ atoms V, ∀ y ∈ atoms V, x ≠ y → max (1/2) (1-η) ≤ dist x y

open ColorStars

theorem joint_spectrum (α η : ℝ) (l : 0 ≤ α) (u : α ≤ 1) (e : 0 < η) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V),
      CompleteSpace V ∧ TopologicalSpace.SeparableSpace V ∧ NearCZero V η ∧
      Polyhedral V ∧ Profile V α ∧ ExtremeGeometry V η ∧ Regularity V := by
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
    polyhedral S,ordered_profile a,
    ⟨countable_atoms S,infinite_atoms S,fun _ => weak_closed,
      fun _ b _ k m => r.trans (separated b k m)⟩,
    ⟨finite_evaluations S,segment_exists S,
      ⟨fun _ => attained_above_half,fun _ => half_sharp v,clipped S⟩,
      sphere_continuous S,fun _ => sphere_attained,fun _ => misses_iff⟩⟩

end
end InfiniteFamilies.Coordinate.OrderedPairs
