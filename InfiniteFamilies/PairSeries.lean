import InfiniteFamilies.PairEnriched
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Analysis.Convex.Combination

/-! Convex series on an exposed face stay on that face. Finite support gives an algebraic convex combination. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {x : V} {w : ℕ → ℝ} {z : ℕ → V}

def ExtremeSeries (x : V) : Prop :=
  ∃ (w : ℕ → ℝ) (z : ℕ → V), (∀ n, 0 ≤ w n) ∧ HasSum w 1 ∧
    (∀ n, z n ∈ atoms V) ∧ HasSum (fun n => w n • z n) x

theorem series_support (p : ∀ n, 0 ≤ w n) (s : HasSum w 1)
    (b : ∀ n, z n ∈ atoms V) (t : HasSum (fun n => w n • z n) x)
    {F : V →L[ℝ] ℝ} (d : ‖F‖ ≤ 1) (q : F x = 1) (l : 0 < w n) :
    F (z n) = 1 := by
  have h (j) : F (z j) ≤ 1 := (upper_eval d _).trans (by
    simpa [Metric.mem_closedBall] using (b j).1)
  apply le_antisymm (h n)
  by_contra! r
  have a (j) : F (w j • z j) ≤ w j := by
    rw [map_smul,smul_eq_mul]
    exact mul_le_of_le_one_right (p j) (h j)
  have u : F (w n • z n) < w n := by
    rw [map_smul,smul_eq_mul]
    exact mul_lt_of_lt_one_right l r
  exact (hasSum_lt a u (F.hasSum t) s).ne q

theorem series_finite (p : ∀ n, 0 ≤ w n) (s : HasSum w 1)
    (t : HasSum (fun n => w n • z n) x) {E : Set V} (h : E.Finite)
    (b : ∀ n, 0 < w n → z n ∈ E) : x ∈ convexHull ℝ E := by
  have r : Tendsto (fun a : Finset ℕ => ∑ i ∈ a, w i) atTop (𝓝 1) := s
  have u : Tendsto (fun a : Finset ℕ => ∑ i ∈ a, w i • z i) atTop (𝓝 x) := t
  have d := (r.inv₀ one_ne_zero).smul u
  rw [inv_one,one_smul] at d
  apply (h.isCompact_convexHull ℝ).isClosed.mem_of_tendsto d
  filter_upwards [r.eventually (lt_mem_nhds zero_lt_one)] with a m
  let A := a.filter (fun i => 0 < w i)
  have v : ∑ i ∈ A, w i = ∑ i ∈ a, w i := by
    exact sum_subset (filter_subset _ _) (fun i l f =>
      le_antisymm (not_lt.mp (fun e => f (mem_filter.mpr ⟨l,e⟩))) (p i))
  have e : ∑ i ∈ A, w i • z i = ∑ i ∈ a, w i • z i := by
    apply sum_subset (filter_subset _ _)
    intro i l f
    have c : w i = 0 := le_antisymm (not_lt.mp (fun e => f (mem_filter.mpr ⟨l,e⟩))) (p i)
    rw [c,zero_smul]
  change (∑ i ∈ a, w i)⁻¹ • (∑ i ∈ a, w i • z i) ∈ _
  rw [← e,← v]
  exact (convex_convexHull ℝ E).centerMass_mem (fun i _ => p i) (v.symm ▸ m)
    (fun i l => subset_convexHull ℝ E (b i (mem_filter.mp l).2))

end
end InfiniteFamilies.Coordinate.OrderedPairs
