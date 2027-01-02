import InfiniteFamilies.PairTests
import Mathlib.Analysis.Convex.KreinMilman

/-! Finite active sets distinguish extreme points. A compact section with finitely many tests is the convex hull of finitely many actual vertices. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def activeSet (T : Set (V →ₗ[ℝ] ℝ)) (x : V) := {f ∈ T | f x = 1}

theorem vertex_unique (T : Set (V →ₗ[ℝ] ℝ)) (d : T.Finite)
    (b : ∀ x : V, ‖x‖ ≤ 1 ↔ ∀ f ∈ T, f x ≤ 1)
    {x y : V} (m : x ∈ atoms V) (u : activeSet T x = activeSet T y) : x = y := by
  have l : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall] using m.1
  let f := fun (t : ℝ) => x + t • (x-y)
  have e (g : V →ₗ[ℝ] ℝ) (h : g ∈ T) : ∀ᶠ t in 𝓝 (0:ℝ), g (f t) ≤ 1 := by
    have z (t) : g (f t) = g x + t * (g x - g y) := by simp [f]
    rcases ((b x).mp l g h).eq_or_lt with a|a
    · have c : g ∈ activeSet T y := u ▸ (show g ∈ activeSet T x from ⟨h,a⟩)
      exact Eventually.of_forall fun t => by rw [z,a,c.2]; norm_num
    have c : Continuous (fun t : ℝ => g x + t * (g x - g y)) := by fun_prop
    have w : g x + 0 * (g x - g y) < 1 := by simpa using a
    filter_upwards [c.continuousAt.eventually (gt_mem_nhds w)] with t v
    rw [z]
    exact v.le
  obtain ⟨r,p,w⟩ := Metric.eventually_nhds_iff.mp ((eventually_all_finite d).mpr e)
  have c (t : ℝ) (h : |t| < r) : f t ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,b]
    exact w (by simpa [Real.dist_eq] using h)
  have h := half_lt_self p
  have a := (half_pos p).le
  have q : x ∈ openSegment ℝ (f (r/2)) (f (-(r/2))) :=
    ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by unfold f; module⟩
  have z := ((mem_extremePoints.mp m).2 _ (c _ (by rwa [abs_of_nonneg a]))
    _ (c _ (by rwa [abs_neg,abs_of_nonneg a])) q).1
  have v : (r/2) • (x-y) = 0 := add_left_cancel (z.trans (add_zero x).symm)
  exact sub_eq_zero.mp ((smul_eq_zero.mp v).resolve_left (half_pos p).ne')

theorem finite_extreme (h : FiniteTests V) : (atoms V).Finite := by
  obtain ⟨T,d,b⟩ := h
  apply Set.Finite.of_finite_image (f := activeSet T) _
    (fun _ m _ _ e => vertex_unique T d b m e)
  exact d.powerset.subset (by rintro _ ⟨x,_,rfl⟩; exact fun _ hx => hx.1)

theorem finite_hull [FiniteDimensional ℝ V] (h : FiniteTests V) :
    convexHull ℝ (atoms V) = Metric.closedBall 0 1 := by
  rw [← ((finite_extreme h).isCompact_convexHull ℝ).isClosed.closure_eq]
  exact closure_convexHull_extremePoints (isCompact_closedBall (0:V) 1) (convex_closedBall _ _)

def Polyhedral (U : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U] :=
  ∀ L : Submodule ℝ U, FiniteDimensional ℝ L →
    (atoms L).Finite ∧ convexHull ℝ (atoms L) = Metric.closedBall 0 1

theorem polyhedral (S : Model) : Polyhedral (X S) := by
  intro L h
  exact ⟨finite_extreme (section_tests L),finite_hull (section_tests L)⟩

end
end InfiniteFamilies.Coordinate.OrderedPairs
