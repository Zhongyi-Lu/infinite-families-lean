import InfiniteFamilies.PairLocalLayers

/-! Above one half the supremum is attained, and the maximum of the coefficient and one half is continuous on the ball. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

theorem excluded_near {x : X S} (p : 1/2 < a) (m : ¬ Admits x a) :
    ∀ᶠ z : X S × ℝ in 𝓝 (x,a), coefficient z.1 ≤ z.2 := by
  obtain ⟨E,d,b,u⟩ := local_layers x p
  have v (e) (h : e ∈ E) :
      ∀ᶠ z : X S × ℝ in 𝓝 (x,a), 1-z.2 < ‖z.1-z.2 • e‖ := by
    have w : 1-a < ‖x-a • e‖ := lt_of_not_ge (fun k => m ⟨by linarith,e,b h,k⟩)
    have c : Continuous (fun z : X S × ℝ => 1-z.2) := by fun_prop
    have f : Continuous (fun z : X S × ℝ => ‖z.1-z.2 • e‖) := by fun_prop
    exact (c.tendsto (x,a)).eventually_lt (f.tendsto (x,a)) w
  filter_upwards [u,(eventually_all_finite d).mpr v,
    (continuous_snd.tendsto (x,a)).eventually (le_mem_nhds (by linarith : 0<a))] with z r l w
  apply le_of_not_gt
  intro g
  obtain ⟨s,q,k⟩ := coeff_gt w g
  obtain ⟨_,e,h,t⟩ := adm_smaller q w k.le
  exact (l e (r e h t)).not_ge t

theorem attained_above_half {x : X S} (p : 1/2 < coefficient x) :
    Admits x (coefficient x) := by
  by_contra m
  have w : Tendsto (fun t : ℝ => (x,t)) (𝓝[<] (coefficient x)) (𝓝 (x,coefficient x)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  have d := w.eventually (excluded_near p m)
  obtain ⟨t,h,q⟩ := (d.and self_mem_nhdsWithin).exists
  exact (not_lt.mpr h) q

theorem clipped (S : Model) :
    ContinuousOn (fun x : X S => max (coefficient x) (1/2)) (Metric.closedBall 0 1) := by
  intro x _
  rw [continuousWithinAt_iff_lower_upperSemicontinuousWithinAt,
    lowerSemicontinuousWithinAt_iff,upperSemicontinuousWithinAt_iff]
  constructor
  · intro a h
    rcases lt_max_iff.mp h with l|l
    · have d := lowerSemicontinuousWithinAt_iff.mp (coeff_lower (finite_evaluations S) x) a l
      exact d.mono fun _ u => u.trans_le (le_max_left _ _)
    exact Eventually.of_forall fun _ => l.trans_le (le_max_right _ _)
  intro a h
  obtain ⟨b,d,l⟩ := exists_between h
  obtain ⟨p,q⟩ := max_lt_iff.mp d
  have c : Continuous (fun y : X S => (y,b)) := by fun_prop
  have w := (c.tendsto x).eventually (excluded_near q (fun k => p.not_ge (adm_coeff k)))
  exact eventually_nhdsWithin_of_eventually_nhds
    (w.mono fun _ u => max_lt (lt_of_le_of_lt u l) (q.trans l))

theorem continuous_above_half {x : X S} (m : ‖x‖ ≤ 1) (p : 1/2 ≤ coefficient x) :
    ContinuousWithinAt coefficient (Metric.closedBall (0:X S) 1) x := by
  have d := clipped S x (by simpa [Metric.mem_closedBall] using m)
  rw [continuousWithinAt_iff_lower_upperSemicontinuousWithinAt]
  refine ⟨coeff_lower (finite_evaluations S) x,?_⟩
  rw [upperSemicontinuousWithinAt_iff]
  intro a h
  have v := upperSemicontinuousWithinAt_iff.mp d.upperSemicontinuousWithinAt a
    (show max (coefficient x) (1/2) < a by rwa [max_eq_left p])
  exact v.mono fun _ l => (max_lt_iff.mp l).1

end
end InfiniteFamilies.Coordinate.OrderedPairs
