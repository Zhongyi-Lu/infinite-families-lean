import InfiniteFamilies.ExtremeHull

/-! Extreme points of a bounded sequence ball are exactly the coordinatewise extreme points. -/
namespace InfiniteFamilies.Coordinate.SequenceHull
open Finset Filter Topology
open scoped Classical
noncomputable section
open Sections
open scoped ENNReal
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {n j : ℕ} {α ε : ℝ}

abbrev Rows (X : Type*) [NormedAddCommGroup X] := lp (fun _ : ℕ => X) ∞

def pack (x : ℕ → X) (a : ∀ i, ‖x i‖ ≤ α) : Rows X :=
  ⟨x,memℓp_infty_iff.mpr ⟨α,by rintro _ ⟨i,rfl⟩; exact a i⟩⟩

omit [NormedSpace ℝ X] in
theorem row_bound (x : Rows X) (i : ℕ) : ‖x i‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm (by simp : (∞ : ℝ≥0∞) ≠ 0) x i

theorem row_extreme {x : Rows X} (p : ∀ i, x i ∈ atoms X) : x ∈ atoms (Rows X) := by
  have b : ‖x‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one
    (fun i => by simpa [Metric.mem_closedBall] using (p i).1)
  refine mem_extremePoints.mpr ⟨by simpa [Metric.mem_closedBall] using b,?_⟩
  rintro y u z v ⟨a,c,l,r,e,d⟩
  rw [Metric.mem_closedBall,dist_zero_right] at u v
  have h (i) : y i = x i ∧ z i = x i := by
    have s : x i ∈ openSegment ℝ (y i) (z i) :=
      ⟨a,c,l,r,e,congrArg (fun w : Rows X => w i) d⟩
    exact (mem_extremePoints.mp (p i)).2 _
      (by simpa [Metric.mem_closedBall] using (row_bound y i).trans u) _
      (by simpa [Metric.mem_closedBall] using (row_bound z i).trans v) s
  exact ⟨lp.ext (funext fun i => (h i).1),lp.ext (funext fun i => (h i).2)⟩

theorem extreme_row {x : Rows X} (p : x ∈ atoms (Rows X)) (i : ℕ) : x i ∈ atoms X := by
  have b : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall] using p.1
  refine mem_extremePoints.mpr ⟨by simpa [Metric.mem_closedBall] using (row_bound x i).trans b,?_⟩
  rintro y u z v ⟨a,c,l,r,e,d⟩
  rw [Metric.mem_closedBall,dist_zero_right] at u v
  have h (t : X) (q : ‖t‖ ≤ 1) (k : ℕ) : ‖if k = i then t else x k‖ ≤ 1 := by
    split
    · exact q
    exact (row_bound x k).trans b
  let Y := pack _ (h y u)
  let Z := pack _ (h z v)
  have s : x ∈ openSegment ℝ Y Z := by
    refine ⟨a,c,l,r,e,?_⟩
    apply lp.ext
    funext k
    change a • (if k = i then y else x k) + c • (if k = i then z else x k) = x k
    by_cases m : k = i
    · simpa [m] using d
    simp only [m,↓reduceIte,← add_smul,e,one_smul]
  have hY : ‖Y‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one (h y u)
  have hZ : ‖Z‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one (h z v)
  obtain ⟨g,t⟩ := (mem_extremePoints.mp p).2 Y (by simpa [Metric.mem_closedBall] using hY)
    Z (by simpa [Metric.mem_closedBall] using hZ) s
  have f : y = Y i := by simp [Y,pack]
  have j : z = Z i := by simp [Z,pack]
  exact ⟨f.trans (congrArg (fun w : Rows X => w i) g),j.trans (congrArg (fun w : Rows X => w i) t)⟩

end
end InfiniteFamilies.Coordinate.SequenceHull
