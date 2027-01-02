import InfiniteFamilies.PairCollapse

/-! One positive extreme component need not give a full convex series at the same point. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

theorem layer_zero {x : X S} (m : x ∈ layer S i) (h : i < k) :
    block S k x = 0 := by
  unfold layer at m
  split at m
  · obtain ⟨f,_,rfl⟩ := m
    rw [peak_at,amplitude_after h,zero_smul]
  · exact (Set.notMem_empty _ m).elim

theorem series_zero {x : X S} (s : ExtremeSeries x) (a : i < j) (b : j < k)
    (t : tight x i j) : block S k x = 0 := by
  have c : Convex ℝ {y : X S | block S k y = 0} := by
    intro y h z d u v _ _ _
    change block S k y = 0 at h
    change block S k z = 0 at d
    change block S k (u • y + v • z) = 0
    rw [map_add,map_smul,map_smul,h,d,smul_zero,smul_zero,add_zero]
  exact convexHull_min (fun y (h : y ∈ layer S i ∪ layer S j) =>
    h.elim (fun r => layer_zero r (a.trans b)) (fun r => layer_zero r b)) c
    (series_layers a t s)

theorem series_gap (S : Model) :
    ∃ x : X S, ‖x‖ = 1 ∧ HasWeight x ∧ ¬ ExtremeSeries x := by
  let p := fun i : ℕ => if i = S.start ∨ i = S.start+1 then (1:ℝ)
    else if i = S.start+2 then 1/2 else 0
  obtain ⟨x,m,h⟩ := prescribed (p := p) S
    (by intro i; unfold p; split_ifs <;> norm_num)
    (by intro i; unfold p; split_ifs <;> norm_num)
    (by intro i l; unfold p; split_ifs <;> first | omega | rfl)
    (by filter_upwards [eventually_ge_atTop (S.start+3)] with i l
        unfold p; split_ifs <;> first | omega | rfl)
  have a : S.start < S.start + 1 := by omega
  have b : S.start + 1 < S.start + 2 := by omega
  have t : tight x S.start (S.start+1) := tight_unit (by simp [h,p]) (by simp [h,p])
  have d (i) (l : ‖block S i x‖ = 1) : i = S.start ∨ i = S.start+1 := by
    by_contra v
    rw [h] at l
    simp only [p,ite_eq_right v] at l
    split at l <;> norm_num at l
  refine ⟨x,le_antisymm m ?_,(hasWeight_iff m).mpr ?_,?_⟩
  · obtain ⟨F,u,v,_⟩ := pair_support a t
    have w := (F.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) u)
    simpa only [v,norm_one] using w
  · rintro ⟨i,j,k,l,v,u,r,s⟩
    have A := d i u
    have B := d j r
    have C := d k s
    omega
  intro s
  have r := h (S.start+2)
  rw [series_zero s a b t,norm_zero] at r
  norm_num [p] at r

end
end InfiniteFamilies.Coordinate.OrderedPairs
