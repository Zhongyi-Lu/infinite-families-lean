import InfiniteFamilies.PairCutoff

/-! Increasing Lipschitz approximations under a gap hypothesis. See Aron and Lohman (1987), Section 4, Question 4. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x y e : V} {s : ℝ}

variable {T : Set (V →ₗ[ℝ] ℝ)}

theorem cutoff_shift (d : Norms T) (x : V) (b : ‖y‖ ≤ 1) (n : ℕ) :
    cutoff T n x ≤ cutoff T n y + n * ‖y-x‖ := by
  have z : 0 ≤ cutoff T n y := below_cutoff (Or.inl rfl)
  refine cutoff_le (add_nonneg z (by positivity)) ?_
  rintro s ⟨_,e,m,h,q⟩
  rw [← sub_le_iff_le_add]
  by_cases p : 0 ≤ s-n*‖y-x‖
  · refine below_cutoff (Or.inr ⟨p,e,m,h,(d _ _).mpr ?_⟩)
    intro g w
    rw [map_sub,map_smul,smul_eq_mul]
    have a := (d e 1).mp (by simpa [Metric.mem_closedBall] using m.1) g w
    rcases a.eq_or_lt with l|l
    · rw [l,mul_one]
      linarith [(d _ _).mp b g w]
    have H := (d _ _).mp q g w
    have Y := (d (y-x) _).mp le_rfl g w
    rw [map_sub,map_smul,smul_eq_mul] at H
    rw [map_sub] at Y
    linarith [mul_le_mul_of_nonneg_right (h g w l) (norm_nonneg (y-x))]
  exact (le_of_not_ge p).trans z

theorem cutoff_lipschitz (d : Norms T) (n : ℕ) :
    LipschitzOnWith n (cutoff T n) (Metric.closedBall 0 1) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x a y b
  have u := cutoff_shift d x (show ‖y‖ ≤ 1 by simpa [Metric.mem_closedBall] using b) n
  have v := cutoff_shift d y (show ‖x‖ ≤ 1 by simpa [Metric.mem_closedBall] using a) n
  rw [norm_sub_rev] at u
  rw [Real.dist_eq,dist_eq_norm,abs_le]
  push_cast
  constructor <;> linarith

def ContinuousApproximation (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  ∃ F : ℕ → V → ℝ, (∀ n : ℕ, LipschitzOnWith n (F n) (Metric.closedBall 0 1)) ∧
    (∀ n, ContinuousOn (F n) (Metric.closedBall 0 1)) ∧
    ∀ x : V, Monotone (fun n => F n x) ∧ Tendsto (fun n => F n x) atTop (𝓝 (coefficient x))

theorem approximate_of_gap (d : Norms T) (h : ∀ e ∈ atoms V, GapAt T e) :
    ContinuousApproximation V :=
  ⟨cutoff T,cutoff_lipschitz d,fun n => (cutoff_lipschitz d n).continuousOn,
    fun x => ⟨cutoff_mono T x,cutoff_converges h x⟩⟩

theorem ordered_approximation (S : Model) : ContinuousApproximation (X S) := by
  obtain ⟨T,d,h⟩ := gap_norms S
  exact approximate_of_gap d (fun e m => h e (by simpa [Metric.mem_closedBall] using m.1))

end
end InfiniteFamilies.Coordinate.OrderedPairs
