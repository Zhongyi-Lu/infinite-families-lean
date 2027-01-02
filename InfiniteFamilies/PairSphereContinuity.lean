import InfiniteFamilies.PairSpherePressure

/-! The restriction of the coefficient to the whole sphere is continuous and takes its optimal weights there. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

theorem excluded_sphere {x : X S} (p : 0 < a) (m : ¬ Admits x a) :
    ∀ᶠ z : X S × ℝ in 𝓝 (x,a), ‖z.1‖ = 1 → coefficient z.1 ≤ z.2 := by
  obtain ⟨E,d,b,u⟩ := sphere_layers x p
  have v (e) (h : e ∈ E) :
      ∀ᶠ z : X S × ℝ in 𝓝 (x,a), 1-z.2 < ‖z.1-z.2 • e‖ := by
    have w : 1-a < ‖x-a • e‖ := lt_of_not_ge (fun k => m ⟨p.le,e,b h,k⟩)
    have c : Continuous (fun z : X S × ℝ => 1-z.2) := by fun_prop
    have f : Continuous (fun z : X S × ℝ => ‖z.1-z.2 • e‖) := by fun_prop
    exact (c.tendsto (x,a)).eventually_lt (f.tendsto (x,a)) w
  filter_upwards [u,(eventually_all_finite d).mpr v,
    (continuous_snd.tendsto (x,a)).eventually (le_mem_nhds p)] with z r l w
  intro e
  apply le_of_not_gt
  intro g
  obtain ⟨s,q,k⟩ := coeff_gt w g
  obtain ⟨_,y,h,t⟩ := adm_smaller q w k.le
  exact (l y (r e y h t)).not_ge t

theorem sphere_attained {x : X S} (m : ‖x‖ = 1) :
    Admits x (coefficient x) := by
  rcases (coeff_pos x).eq_or_lt with p|p
  · obtain ⟨f,b⟩ := has_extreme S
    rw [← p]
    exact ⟨le_rfl,peak S S.start f,peak_extreme b le_rfl,by simp [m]⟩
  by_contra h
  have w : Tendsto (fun t : ℝ => (x,t)) (𝓝[<] (coefficient x)) (𝓝 (x,coefficient x)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  obtain ⟨t,l,q⟩ := ((w.eventually (excluded_sphere p h)).and self_mem_nhdsWithin).exists
  exact (not_lt.mpr (l m)) q

theorem sphere_continuous (S : Model) : ContinuousOn coefficient (Metric.sphere (0:X S) 1) := by
  intro x _
  rw [continuousWithinAt_iff_lower_upperSemicontinuousWithinAt,
    lowerSemicontinuousWithinAt_iff,upperSemicontinuousWithinAt_iff]
  constructor
  · intro a h
    exact (lowerSemicontinuousWithinAt_iff.mp (coeff_lower (finite_evaluations S) x) a h).filter_mono
      (nhdsWithin_mono x Metric.sphere_subset_closedBall)
  intro a h
  obtain ⟨b,d,l⟩ := exists_between h
  have c : Continuous (fun y : X S => (y,b)) := by fun_prop
  have w := (c.tendsto x).eventually (excluded_sphere ((coeff_pos x).trans_lt d)
    (fun k => d.not_ge (adm_coeff k)))
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds w] with y e u
  exact (u (by simpa [Metric.mem_sphere] using e)).trans_lt l

end
end InfiniteFamilies.Coordinate.OrderedPairs
