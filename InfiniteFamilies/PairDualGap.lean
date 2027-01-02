import InfiniteFamilies.PairSplit

/-! Pass the gap from a norming family to all extreme points of the real dual ball. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x y e : V} {s : ℝ}

theorem transfer_gap {T : Set (V →ₗ[ℝ] ℝ)} (d : Norms T) (b : ‖x‖ ≤ 1)
    (w : GapAt T x) :
    ∃ r : ℝ, r < 1 ∧ ∀ f ∈ atoms (V →L[ℝ] ℝ), f x ≠ 1 → f x ≤ r := by
  obtain ⟨r,p,u⟩ := w
  have h (g) (m : g ∈ T) (l : g x ≠ 1) : g x ≤ r :=
    u g m (lt_of_le_of_ne ((d _ _).mp b g m) l)
  refine ⟨r,p,?_⟩
  intro f m z
  have l : ‖f‖ ≤ 1 := by simpa [Metric.mem_closedBall] using m.1
  obtain ⟨G,H,a,q,v,i,j,k,t,e⟩ := gap_split d x h l
  rcases q.eq_or_lt with A|A
  · rw [← e,i]
    linarith [show H x ≤ r by simpa [← A] using j]
  rcases v.eq_or_lt with U|U
  · have D := t (-x)
    rw [map_neg,U,sub_self,zero_mul] at D
    exact (z (le_antisymm ((upper_eval l x).trans b) (by linarith [e x]))).elim
  obtain ⟨g,M,L⟩ := scaled_test A k
  obtain ⟨w,N,R⟩ := scaled_test (sub_pos.mpr U) t
  have o : a • g + (1-a) • w = f := by
    ext y
    change a * g y + (1-a) * w y = f y
    rw [L,R,e]
  have E : f = g := ((mem_extremePoints.mp m).2 g
    (by simpa [Metric.mem_closedBall] using M) w (by simpa [Metric.mem_closedBall] using N)
    ⟨a,1-a,A,sub_pos.mpr U,by ring,o⟩).1.symm
  apply (z ?_).elim
  rw [E]
  exact (mul_left_cancel₀ A.ne' (by rw [L,i,mul_one]))

theorem dual_gap (S : Model) : DualGap (X S) := by
  obtain ⟨T,d,h⟩ := gap_norms S
  exact fun x b => transfer_gap d b.le (h x b.le)

end
end InfiniteFamilies.Coordinate.OrderedPairs
