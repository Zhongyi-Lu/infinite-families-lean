import InfiniteFamilies.PairVertices

/-! Every extreme point is a peak of an ambient extreme point. There are countably many. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

theorem has_extreme (S : Model) : (extremes S.cover).Nonempty := by
  obtain ⟨f,d,_⟩ := midpoint_extreme S.independent (zero_signed S.cover)
  exact ⟨f,d⟩

theorem isolated_block (S : Model) (l : S.start ≤ j) :
    ∃ y : X S, ‖block S j y‖ = 1/2 ∧ ∀ i, i ≠ j → block S i y = 0 := by
  obtain ⟨f,m⟩ := has_extreme S
  let a := (1/2:ℝ) / (1+weight S j)
  have h := wp S j
  refine ⟨a • peak S j (part S j f),?_,?_⟩
  · rw [map_smul,peak_at,part_part,ite_eq_left rfl,amplitude_top l,norm_smul,norm_smul,
      component_one m,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (show 0 < a by unfold a; positivity),
      abs_of_pos (by positivity : 0 < 1+weight S j),mul_one]
    exact div_mul_cancel₀ _ (by positivity : 1+weight S j ≠ 0)
  intro i h
  simp [peak_at,part_part,h]

theorem outside {x : X S} (m : x ∈ atoms (X S)) : ¬ ‖view S x‖ ≤ 1 := by
  intro b
  obtain ⟨j,u,d⟩ := ((eventually_ge_atTop S.start).and
    ((vanishes x).norm.eventually (gt_mem_nhds (by norm_num : ‖(0 : Y S)‖ < (1/2:ℝ))))).exists
  obtain ⟨y,l,h⟩ := isolated_block S u
  have k (z : X S) (e : ∀ i, ‖block S i z‖ = ‖block S i y‖) :
      x + z ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    refine (norm_view _).trans (of_parts zero_le_one fun i => ?_)
    change ‖block S i (x+z)‖ ≤ 1
    rw [map_add]
    refine (norm_add_le _ _).trans ?_
    rw [e]
    by_cases t : i = j
    · subst i
      rw [l]
      have a : ‖block S j x‖ < 1/2 := d
      linarith
    rw [h i t,norm_zero,add_zero]
    exact (part_le i (view S x)).trans b
  have g : x ∈ openSegment ℝ (x+y) (x+ -y) :=
    ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by module⟩
  have v := ((mem_extremePoints.mp m).2 _ (k y (fun _ => rfl))
    _ (k (-y) (fun i => by simp)) g).1
  have z : y = 0 := add_left_cancel (v.trans (add_zero x).symm)
  norm_num [z] at l

theorem atom_iff {x : X S} :
    x ∈ atoms (X S) ↔ ∃ j ≥ S.start, x ∈ peak S j '' extremes S.cover := by
  constructor
  · intro m
    have b : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall] using m.1
    have t : ∃ i, 1 < ‖block S i x‖ := by
      by_contra! h
      exact outside m (of_parts zero_le_one h)
    obtain ⟨j,d⟩ := t
    obtain ⟨l,t,p,q,u⟩ := peak_profile b d
    obtain ⟨f,z,v,w,e⟩ := blend_split u
    refine ⟨j,l,peak_atom_form m l v ?_⟩
    rcases q.eq_or_lt with g|g
    · simpa [g] using e
    have a := (peak_bound j f).trans v
    have c := (norm_view z).trans w
    exact ((mem_extremePoints.mp m).2 _
      (by rw [Metric.mem_closedBall,dist_zero_right]; exact a) _
      (by rw [Metric.mem_closedBall,dist_zero_right]; exact c)
      ⟨t,1-t,p,sub_pos.mpr g,by ring,e⟩).1
  rintro ⟨j,l,f,b,rfl⟩
  exact peak_extreme b l

theorem countable_atoms (S : Model) : (atoms (X S)).Countable := by
  have e : atoms (X S) = ⋃ j : {j // S.start ≤ j}, peak S j '' extremes S.cover := by
    ext x
    rw [atom_iff,Set.mem_iUnion]
    exact ⟨fun ⟨j,l,h⟩ => ⟨⟨j,l⟩,h⟩,fun ⟨j,h⟩ => ⟨j,j.property,h⟩⟩
  rw [e]
  exact Set.countable_iUnion fun j => (peak_finite j.property).countable

end
end InfiniteFamilies.Coordinate.OrderedPairs
