import InfiniteFamilies.PrimalEstimates

/-! Saturation holds in arbitrary closed infinite-dimensional subspaces.
This verifies the primal hypothesis as well as compactness in Question 6.2. -/
namespace InfiniteFamilies.Coordinate.LocalPrimal
open Finset Filter Topology
open scoped Classical ZeroAtInfty lp
noncomputable section
variable {F : Set (Finset ℕ)} {hf : FullCover F} {Y : Submodule ℝ (Dual.X hf)}
  {J : Set (Finset ℕ)} {i j n : ℕ} {s : Finset ℕ} {b ε : ℝ}

theorem series_copy [CompleteSpace Y] (y : ℕ → Y) (B : ℝ) (p : 0 < B)
    (h : ∀ (a : ℕ → ℝ) (d : Finset ℕ) {b : ℝ}, 0 ≤ b → (∀ i ∈ d, |a i| ≤ b) →
      ‖combo y a d‖ ≤ B*b)
    (l : ∀ (a : ℕ → ℝ) (d : Finset ℕ), ∀ i ∈ d, |a i| ≤ 2 * ‖combo y a d‖) :
    ∃ Z : Submodule ℝ Y, IsClosed (Z : Set Y) ∧ Nonempty (C₀(ℕ,ℝ) ≃L[ℝ] Z) := by
  have series (a : C₀(ℕ,ℝ)) : Summable fun i => a i • y i := by
    apply summable_iff_vanishing.mpr
    intro e he
    obtain ⟨ε,t,b⟩ := Metric.mem_nhds_iff.mp he
    obtain ⟨N,w⟩ := null_c0 a _ (div_pos (half_pos t) p)
    refine ⟨range N,fun d hd => b ?_⟩
    rw [Metric.mem_ball,dist_zero_right]
    apply lt_of_le_of_lt (h a d (div_pos (half_pos t) p).le fun i hi =>
      w i (not_lt.mp (mt mem_range.mpr (disjoint_left.mp hd hi))))
    rw [mul_div_cancel₀ _ p.ne']
    exact half_lt_self t
  let L : C₀(ℕ,ℝ) →ₗ[ℝ] Y :=
    { toFun := fun a => ∑' i, a i • y i
      map_add' := by
        intro a b
        change ∑' i, (a i + b i) • y i = _
        simp_rw [add_smul]
        exact (series a).tsum_add (series b)
      map_smul' := by
        intro c a
        change ∑' i, (c * a i) • y i = _
        simp_rw [mul_smul]
        exact (series a).tsum_const_smul c }
  have lim (a : C₀(ℕ,ℝ)) :
      Tendsto (fun n => ‖combo y a (range n)‖) atTop (𝓝 ‖L a‖) :=
    (series a).hasSum.tendsto_sum_nat.norm
  let T := L.mkContinuous B fun a => le_of_tendsto (lim a)
    (Eventually.of_forall fun n => h _ _ (norm_nonneg a) fun i _ => (c0_bound a _).mp le_rfl i)
  have low (a : C₀(ℕ,ℝ)) : ‖a‖ ≤ 2 * ‖T a‖ := by
    rw [c0_bound]
    intro i
    exact ge_of_tendsto ((lim a).const_mul 2) ((eventually_gt_atTop i).mono fun n hn =>
      l _ _ i (mem_range.mpr hn))
  have anti := T.antilipschitz_of_bound (K := ⟨2,by norm_num⟩) low
  have cl := anti.isClosed_range T.uniformContinuous
  exact ⟨LinearMap.range T.toLinearMap,cl,
    ⟨ContinuousLinearMap.equivRange (f := T) anti.injective cl⟩⟩

theorem saturated (hf : FullCover F) (size : Dual.LocalSize F) :
    HilbertObstruction.Saturated C₀(ℕ,ℝ) (Dual.X hf) := by
  intro Y closed big
  have : CompleteSpace Y := closed.completeSpace_coe
  obtain ⟨J,sub,N,D,p,h,a⟩ := dichotomy size big
  let u := build a N
  exact series_copy u.y (2 * D) (by positivity)
    (fun v d _ => upper u sub h v d) (fun v d _ hi => lower u v d hi)

theorem counterexample :
    ∃ (F : Set (Finset ℕ)) (hf : FullCover F), IsCompact (plot F) ∧
      (⋂ n : ℕ, derivedSet^[n] (plot F)) = {(∅ : Set ℕ).boolIndicator} ∧
      Dual.LocalSize F ∧ HilbertObstruction.Saturated C₀(ℕ,ℝ) (Dual.X hf) ∧
      ¬ Dual.OneSaturated hf ∧
      (∃ Z : Submodule ℝ (Dual.Star hf), IsClosed (Z : Set (Dual.Star hf)) ∧
        Nonempty (ℓ²(ℕ,ℝ) ≃L[ℝ] Z)) ∧
      ∃ T : Dual.X hf →L[ℝ] ℓ²(ℕ,ℝ), Function.Surjective T :=
  ⟨History.family,History.cover,History.closed.isCompact,History.omega_derivative,
    History.local_size,saturated _ History.local_size,History.not_saturated,
    History.dual_copy,History.quotient,History.quotient_onto⟩
end
end InfiniteFamilies.Coordinate.LocalPrimal
