import InfiniteFamilies.FrontBlocks

/-! Balanced binary averages in any real normed space and a common depth for scalar tails. -/
namespace InfiniteFamilies.Coordinate.SequenceHull
open Finset Filter Topology
open scoped Classical
noncomputable section
open Sections
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {S : Set X}
variable {x y : X} {m n : ℕ} {ε t : ℝ}

def averages (S : Set X) : ℕ → Set X
  | 0 => S
  | n+1 => {z | ∃ x ∈ averages S n, ∃ y ∈ averages S n, z = halfSum x y}

theorem avg_mono (S : Set X) : Monotone (averages S) := by
  apply monotone_nat_of_le_succ
  intro n x m
  rw [averages]
  exact ⟨x,m,x,m,by unfold halfSum; module⟩

theorem avg_hull (h : x ∈ averages S n) : x ∈ convexHull ℝ S := by
  induction n generalizing x with
  | zero => exact subset_convexHull ℝ _ h
  | succ n ih =>
    rw [averages] at h
    obtain ⟨a,b,c,d,rfl⟩ := h
    exact (convex_convexHull ℝ _) (ih b) (ih d)
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num) (by norm_num)

theorem avg_bound (h : x ∈ averages ((Metric.closedBall (0:X) 1).extremePoints ℝ) n) :
    ‖x‖ ≤ 1 := by
  have m := convexHull_min (s := (Metric.closedBall (0:X) 1).extremePoints ℝ)
    (fun _ h => h.1) (convex_closedBall _ _ ) (avg_hull h)
  simpa [Metric.mem_closedBall] using m

def signs : Set ℝ := {a | |a| = 1}

theorem scalar_avg (p : |t| ≤ 1) (n : ℕ) :
    ∃ u ∈ averages signs n, |t-u| ≤ (1/2:ℝ)^n * 2 := by
  induction n generalizing t with
  | zero =>
    refine ⟨1,abs_one,?_⟩
    rw [pow_zero,one_mul,abs_le]
    constructor <;> linarith [(abs_le.mp p).1,(abs_le.mp p).2]
  | succ n ih =>
    obtain ⟨a,b⟩ := abs_le.mp p
    let c : ℝ := if 0 ≤ t then 1 else -1
    have d : |2*t-c| ≤ 1 := by
      unfold c
      split <;> rw [abs_le] <;> constructor <;> linarith
    obtain ⟨u,m,l⟩ := ih d
    have e : c ∈ averages signs 0 := by
      change |c| = 1
      unfold c
      split <;> simp
    rw [averages]
    refine ⟨_,⟨c,avg_mono signs (Nat.zero_le n) e,u,m,rfl⟩,?_⟩
    change |t-((1/2)*c+(1/2)*u)| ≤ _
    rw [show t-((1/2)*c+(1/2)*u) = (1/2)*(2*t-c-u) by ring,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<1/2),pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left l (by norm_num)

theorem scalar_depth (p : 0 < ε) :
    ∃ n, ∀ t : ℝ, |t| ≤ 1 → ∃ u ∈ averages signs n, |t-u| < ε := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  obtain ⟨n,m⟩ := (h.eventually (gt_mem_nhds (half_pos p))).exists
  refine ⟨n,fun t ht => ?_⟩
  obtain ⟨u,b,d⟩ := scalar_avg ht n
  exact ⟨u,b,d.trans_lt (by linarith)⟩

end
end InfiniteFamilies.Coordinate.SequenceHull
