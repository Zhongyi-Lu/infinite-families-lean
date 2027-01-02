import InfiniteFamilies.PairEvaluations

/-! A weight strictly above one half confines the extreme component to a locally finite collection of layers. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

theorem adm_smaller {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x : V} (m : Admits x b) (p : 0 ≤ a) (u : a ≤ b) : Admits x a := by
  obtain ⟨_,e,h,d⟩ := m
  have l : ‖e‖ ≤ 1 := by simpa [Metric.mem_closedBall] using h.1
  refine ⟨p,e,h,?_⟩
  rw [show x - a • e = (x-b • e) + (b-a) • e by module]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr u)]
  linarith [mul_le_of_le_one_right (sub_nonneg.mpr u) l]

theorem peak_pressure {x : X S} {e : X S} (h : e ∈ layer S n)
    (m : ‖x-a • e‖ ≤ 1-a) (p : 1/2 < a) : 2*a-1 ≤ ‖block S n x‖ := by
  unfold layer at h
  split at h
  · rename_i l
    obtain ⟨f,b,rfl⟩ := h
    have r := (first_bound _ n).trans
      (mul_le_mul_of_nonneg_right m (add_pos zero_lt_one (wp S n)).le)
    rw [map_sub,map_smul,norm_sub_rev] at r
    have d := norm_le_norm_sub_add (a • block S n (peak S n f)) (block S n x)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0<a),peak_norm b,amplitude_top l] at d
    linarith [mul_pos (by linarith : 0 < 2*a-1) (wp S n)]
  exact (Set.notMem_empty _ h).elim

theorem local_layers (x : X S) (q : 1/2 < a) :
    ∃ E : Set (X S), E.Finite ∧ E ⊆ atoms (X S) ∧
      ∀ᶠ z : X S × ℝ in 𝓝 (x,a), ∀ e ∈ atoms (X S),
        ‖z.1-z.2 • e‖ ≤ 1-z.2 → e ∈ E := by
  let c := (2*a-1)/2
  have p : 0 < c := by unfold c; linarith
  obtain ⟨N,d⟩ := eventually_atTop.1 ((vanishes x).norm.eventually
    (gt_mem_nhds (show ‖(0:Y S)‖ < c by simpa using p)))
  refine ⟨⋃ i ∈ Set.Iio N, layer S i,(Set.finite_Iio N).biUnion (fun i _ => layer_finite S i),
    Set.iUnion₂_subset (fun i _ => layer_atoms S i),?_⟩
  have h : Continuous (fun z : X S × ℝ => 2*z.2 - 1 - ‖z.1-x‖*(1+S.c)) := by fun_prop
  have u : c < 2*a - 1 - ‖x-x‖*(1+S.c) := by simp only [sub_self,norm_zero,zero_mul,sub_zero]; unfold c; linarith
  filter_upwards [(h.tendsto (x,a)).eventually (lt_mem_nhds u)] with z g
  intro e l w
  obtain ⟨i,r,t⟩ := atom_iff.mp l
  have y : e ∈ layer S i := by rwa [layer,ite_eq_left r]
  refine Set.mem_iUnion₂.mpr ⟨i,?_,y⟩
  change i < N
  change c < 2*z.2 - 1 - ‖z.1-x‖*(1+S.c) at g
  have U := mul_nonneg (norm_nonneg (z.1-x)) (add_pos zero_lt_one S.pos).le
  by_contra! A
  have a' := peak_pressure y w (by linarith)
  have b : ‖block S i (z.1-x)‖ ≤ ‖z.1-x‖*(1+S.c) :=
    (part_le i (view S (z.1-x))).trans (view_bound _)
  rw [map_sub] at b
  have j : ‖block S i x‖ < c := d i A
  linarith [norm_le_norm_sub_add (block S i z.1) (block S i x)]

end
end InfiniteFamilies.Coordinate.OrderedPairs
