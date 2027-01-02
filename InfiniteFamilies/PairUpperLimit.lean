import InfiniteFamilies.PairSemicontinuity

/-! Radial control implies control from all directions. This implication does not require polyhedrality. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x y e : V} {s : ℝ}

theorem radial_compare (m : Admits y s) (u : 0 ≤ r) (d : r * ‖x-y‖ ≤ 1-r) :
    Admits (r • x) (r*s) := by
  obtain ⟨p,e,b,h⟩ := m
  refine ⟨mul_nonneg u p,e,b,?_⟩
  rw [show r • x - (r*s) • e = r • (x-y) + r • (y-s • e) by module]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg u]
  linarith [mul_le_mul_of_nonneg_left h u]

theorem radial_upper {l : ℝ}
    (h : Tendsto (fun r : ℝ => coefficient (r • x)) (𝓝[<] 1) (𝓝 l)) (b : l < a) :
    ∀ᶠ y in 𝓝 x, coefficient y < a := by
  have u : Tendsto (fun r : ℝ => r*a) (𝓝[<] 1) (𝓝 a) := by
    have k : Tendsto (fun r : ℝ => r*a) (𝓝[<] 1) (𝓝 (1*a)) :=
      (show Continuous (fun r : ℝ => r*a) by fun_prop).continuousAt.continuousWithinAt
    rwa [one_mul] at k
  obtain ⟨r,⟨p,q⟩,m⟩ := (Track.left_range.and (h.eventually_lt u b)).exists
  filter_upwards [Metric.ball_mem_nhds x (sub_pos.mpr q)] with y d
  have v : ‖x-y‖ < 1-r := by simpa [Metric.mem_ball,dist_eq_norm,norm_sub_rev y x] using d
  have w : r * ‖x-y‖ ≤ 1-r := (mul_le_of_le_one_left (norm_nonneg _) q.le).trans v.le
  refine lt_of_le_of_lt (b := coefficient (r • x) / r) ?_ ((div_lt_iff₀ p).mpr ?_)
  · exact coeff_le (div_nonneg (coeff_pos _) p.le) (fun s e =>
      (le_div_iff₀ p).mpr (by rw [mul_comm]; exact adm_coeff (radial_compare e p.le w)))
  simpa [mul_comm] using m

theorem radial_criterion (h : FiniteEvaluations V) (m : ‖x‖ ≤ 1) :
    ContinuousWithinAt coefficient (Metric.closedBall (0:V) 1) x ↔
      Tendsto (fun r : ℝ => coefficient (r • x)) (𝓝[<] 1) (𝓝 (coefficient x)) := by
  constructor
  · intro u
    have e : Tendsto (fun r : ℝ => r • x) (𝓝[<] 1) (𝓝 x) := by
      have g : Tendsto (fun r : ℝ => r • x) (𝓝[<] 1) (𝓝 ((1:ℝ) • x)) :=
        (show Continuous (fun r : ℝ => r • x) by fun_prop).continuousAt.continuousWithinAt
      rwa [one_smul] at g
    apply u.tendsto.comp
    refine tendsto_nhdsWithin_iff.mpr ⟨e,Track.left_range.mono ?_⟩
    intro r a
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos a.1]
    exact (mul_le_of_le_one_right a.1.le m).trans a.2.le
  intro u
  rw [continuousWithinAt_iff_lower_upperSemicontinuousWithinAt]
  refine ⟨coeff_lower h _,?_⟩
  rw [upperSemicontinuousWithinAt_iff]
  exact fun _ b => eventually_nhdsWithin_of_eventually_nhds (radial_upper u b)

end
end InfiniteFamilies.Coordinate.OrderedPairs
