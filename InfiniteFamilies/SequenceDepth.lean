import InfiniteFamilies.SequenceAtoms

/-! The uniform approximation criterion at any radius, with dyadic equal weights. -/
namespace InfiniteFamilies.Coordinate.SequenceHull
open Finset Filter Topology
open scoped Classical
noncomputable section
open Sections
open scoped ENNReal
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {n j : ℕ} {α ε : ℝ}

theorem avg_closure (S : Set X) : closure (convexHull ℝ S) = closure (⋃ n, averages S n) := by
  have c : ∀ x ∈ ⋃ n, averages S n, ∀ y ∈ ⋃ n, averages S n,
      halfSum x y ∈ ⋃ n, averages S n := by
    intro x h y k
    obtain ⟨m,a⟩ := Set.mem_iUnion.mp h
    obtain ⟨n,b⟩ := Set.mem_iUnion.mp k
    refine Set.mem_iUnion.mpr ⟨max m n + 1,?_⟩
    rw [averages]
    exact ⟨x,avg_mono _ (le_max_left _ _) a,y,avg_mono _ (le_max_right _ _) b,rfl⟩
  refine Set.Subset.antisymm (closure_minimal ?_ isClosed_closure)
    (closure_mono (Set.iUnion_subset fun _ _ h => avg_hull h))
  exact convexHull_min (fun x m => subset_closure (Set.mem_iUnion.mpr ⟨0,m⟩)) (convex_closure c)

theorem rows_avg {x : Rows X} (h : ∀ i, x i ∈ averages (atoms X) n) :
    x ∈ averages (atoms (Rows X)) n := by
  induction n generalizing x with
  | zero => exact row_extreme h
  | succ n ih =>
    simp only [averages] at h
    choose y a z b e using h
    let Y := pack y (fun i => avg_bound (a i))
    let Z := pack z (fun i => avg_bound (b i))
    rw [averages]
    exact ⟨Y,ih a,Z,ih b,lp.ext (funext e)⟩

theorem avg_row {x : Rows X} (h : x ∈ averages (atoms (Rows X)) n) (i) :
    x i ∈ averages (atoms X) n := by
  induction n generalizing x with
  | zero => exact extreme_row h i
  | succ n ih =>
    rw [averages] at h ⊢
    obtain ⟨y,a,z,b,rfl⟩ := h
    exact ⟨_,ih a,_,ih b,rfl⟩

theorem sequence_criterion (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (α : ℝ) :
    Metric.closedBall (0 : Rows X) α ⊆ body (Rows X) ↔
    ∀ ε : ℝ, 0 < ε → ∃ n, ∀ x : X, ‖x‖ ≤ α →
      ∃ y ∈ averages (atoms X) n, ‖x-y‖ < ε := by
  constructor
  · intro h ε u
    by_contra! z
    choose x m d using z
    let f := pack x m
    have l : ‖f‖ ≤ α := lp.norm_le_of_forall_le' α m
    have b := h (show f ∈ Metric.closedBall 0 α by simpa [Metric.mem_closedBall] using l)
    unfold body at b
    rw [avg_closure] at b
    obtain ⟨g,j,v⟩ := Metric.mem_closure_iff.mp b ε u
    obtain ⟨n,k⟩ := Set.mem_iUnion.mp j
    rw [dist_eq_norm] at v
    exact (d n (g n) (avg_row k n)).not_gt ((row_bound (f-g) n).trans_lt v)
  intro h f m
  rw [Metric.mem_closedBall,dist_zero_right] at m
  apply Metric.mem_closure_iff.mpr
  intro ε u
  obtain ⟨n,b⟩ := h (ε/2) (half_pos u)
  choose y v d using fun i => b (f i) ((row_bound f i).trans m)
  let g := pack y fun i => avg_bound (v i)
  have r : ‖f-g‖ ≤ ε/2 := lp.norm_le_of_forall_le (half_pos u).le fun i => (d i).le
  exact ⟨g,avg_hull (rows_avg v),by rw [dist_eq_norm]; exact r.trans_lt (half_lt_self u)⟩

end
end InfiniteFamilies.Coordinate.SequenceHull
