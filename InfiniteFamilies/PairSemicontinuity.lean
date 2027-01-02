import InfiniteFamilies.PairSegmentSpectrum
import Mathlib.Topology.Semicontinuity.Basic

/-! A norming family taking only finitely many values at each extreme point gives lower semicontinuity. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x y e : V} {s : ℝ}

theorem coeff_pos (x : V) : 0 ≤ coefficient x := by
  apply le_csSup _ (Set.mem_insert 0 {s | Admits x s})
  refine ⟨1,?_⟩
  rintro y (rfl|l)
  · exact zero_le_one
  · exact adm_le l

theorem coeff_gt (p : 0 ≤ a) (h : a < coefficient x) : ∃ s, Admits x s ∧ a < s := by
  by_contra! w
  exact h.not_ge (coeff_le p w)

def FiniteEvaluations (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  ∃ T : Set (V →ₗ[ℝ] ℝ), (∀ x r, ‖x‖ ≤ r ↔ ∀ f ∈ T, f x ≤ r) ∧
    ∀ e ∈ atoms V, ((fun f : V →ₗ[ℝ] ℝ => f e) '' T).Finite

theorem nearby_adm (m : FiniteEvaluations V) (h : e ∈ atoms V)
    (v : ‖x - s • e‖ ≤ 1-s) (p : 0 ≤ a) (q : a < s) :
    ∀ᶠ y in 𝓝[Metric.closedBall (0:V) 1] x, Admits y a := by
  obtain ⟨T,norm,fin⟩ := m
  have gap (c : ℝ) :
      ∀ᶠ y in 𝓝 x, c < 1 → ‖y-x‖ < (s-a)*(1-c) := by
    by_cases r : c < 1
    · have w := mul_pos (sub_pos.mpr q) (sub_pos.mpr r)
      filter_upwards [Metric.ball_mem_nhds x w] with y l
      exact fun _ => by simpa [Metric.mem_ball,dist_eq_norm] using l
    exact Eventually.of_forall (fun _ u => (r u).elim)
  have u := (eventually_all_finite (fin e h)).mpr (fun c _ => gap c)
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds u] with y b g
  refine ⟨p,e,h,(norm _ _).mpr ?_⟩
  intro f d
  have w : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall] using b
  have l := (norm e 1).mp (by simpa [Metric.mem_closedBall] using h.1) f d
  rw [map_sub,map_smul,smul_eq_mul]
  rcases l.eq_or_lt with L|L
  · rw [L,mul_one]
    linarith [(norm _ _).mp w f d]
  have z := g (f e) ⟨f,d,rfl⟩ L
  have k := (norm _ _).mp v f d
  have i := (norm (y-x) _).mp le_rfl f d
  rw [map_sub,map_smul,smul_eq_mul] at k
  rw [map_sub] at i
  linarith

theorem coeff_lower (m : FiniteEvaluations V) (x : V) :
    LowerSemicontinuousWithinAt coefficient (Metric.closedBall (0:V) 1) x := by
  rw [lowerSemicontinuousWithinAt_iff]
  intro a h
  rcases lt_or_ge a 0 with l|l
  · exact Eventually.of_forall (fun y => l.trans_le (coeff_pos y))
  obtain ⟨s,⟨_,e,g,d⟩,v⟩ := coeff_gt l h
  obtain ⟨t,p,q⟩ := exists_between v
  exact (nearby_adm m g d (l.trans p.le) q).mono fun _ w => p.trans_le (adm_coeff w)

end
end InfiniteFamilies.Coordinate.OrderedPairs
