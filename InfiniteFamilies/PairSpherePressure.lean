import InfiniteFamilies.PairHalfSpectrum

/-! No cancellation at a peak contributing with positive weight to a sphere point. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

theorem sphere_pressure {x : X S} {f : Y S} (w : ‖x‖ = 1) (p : 0 < a)
    (l : S.start ≤ n) (m : f ∈ extremes S.cover)
    (h : ‖x-a • peak S n f‖ ≤ 1-a) : a ≤ ‖block S n x‖ := by
  obtain ⟨i,j,v,t⟩ := sphere_pair w
  let e := peak S n f
  have b : ‖e‖ ≤ 1 := by simpa [Metric.mem_closedBall] using (peak_extreme m l).1
  have d := pair_bound b v
  have u := adm_bound p.le h v
  change ‖x-a • e‖ ≤ 1-a at h
  have k (r) : ‖block S r x‖ ≤ ‖block S r (x-a • e)‖ + a * ‖block S r e‖ := by
    have g := norm_le_norm_sub_add (block S r x) (a • block S r e)
    rw [map_sub,map_smul]
    rwa [norm_smul,Real.norm_eq_abs,abs_of_pos p] at g
  have g := (norm_pair _ _).mp h i j v
  have y : tight e i j := by
    apply le_antisymm d
    apply (mul_le_mul_iff_right₀ p).mp
    unfold tight at t
    change ‖block S i x‖ + weight S i * ‖block S j x‖ ≤
      (1-a)*(1+weight S i) + a*(‖block S i e‖ + weight S i * ‖block S j e‖) at u
    linarith
  have A : a ≤ a * ‖block S n e‖ := by
    unfold e
    rw [peak_norm m,amplitude_top l]
    exact le_mul_of_one_le_right p.le (le_add_of_nonneg_right (wp S n).le)
  have z := touches_peak m y
  unfold tight at y t
  apply A.trans
  rcases z with r|r
  · subst i
    linarith [mul_le_mul_of_nonneg_left (k j) (wp S n).le,
      congrArg (fun r => a*r) y,norm_nonneg (block S n (x-a • e))]
  subst j
  apply (mul_le_mul_iff_right₀ (wp S i)).mp
  linarith [k i,congrArg (fun r => a*r) y,
    mul_nonneg (wp S i).le (norm_nonneg (block S n (x-a • e)))]

theorem sphere_layers (x : X S) (q : 0 < a) :
    ∃ E : Set (X S), E.Finite ∧ E ⊆ atoms (X S) ∧
      ∀ᶠ z : X S × ℝ in 𝓝 (x,a), ‖z.1‖ = 1 → ∀ e ∈ atoms (X S),
        ‖z.1-z.2 • e‖ ≤ 1-z.2 → e ∈ E := by
  obtain ⟨N,d⟩ := eventually_atTop.1 ((vanishes x).norm.eventually
    (gt_mem_nhds (show ‖(0:Y S)‖ < a/2 by simpa using half_pos q)))
  refine ⟨⋃ i ∈ Set.Iio N, layer S i,(Set.finite_Iio N).biUnion (fun i _ => layer_finite S i),
    Set.iUnion₂_subset (fun i _ => layer_atoms S i),?_⟩
  have h : Continuous (fun z : X S × ℝ => z.2 - ‖z.1-x‖*(1+S.c)) := by fun_prop
  have u : a/2 < a - ‖x-x‖*(1+S.c) := by simpa using half_lt_self q
  filter_upwards [(h.tendsto (x,a)).eventually (lt_mem_nhds u)] with z g
  intro Q e l w
  obtain ⟨i,r,f,m,rfl⟩ := atom_iff.mp l
  have y : peak S i f ∈ layer S i := by rw [layer,ite_eq_left r]; exact ⟨f,m,rfl⟩
  refine Set.mem_iUnion₂.mpr ⟨i,?_,y⟩
  change i < N
  change a/2 < z.2 - ‖z.1-x‖*(1+S.c) at g
  have U := mul_nonneg (norm_nonneg (z.1-x)) (add_pos zero_lt_one S.pos).le
  by_contra! A
  have R := sphere_pressure Q (by linarith : 0 < z.2) r m w
  have b : ‖block S i (z.1-x)‖ ≤ ‖z.1-x‖*(1+S.c) :=
    (part_le i (view S (z.1-x))).trans (view_bound _)
  rw [map_sub] at b
  have j : ‖block S i x‖ < a/2 := d i A
  linarith [norm_le_norm_sub_add (block S i z.1) (block S i x)]

end
end InfiniteFamilies.Coordinate.OrderedPairs
