import InfiniteFamilies.PairGeneration

/-! Uniform dyadic mixing of two equal-depth approximants in a real normed space. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {x y z w : V}

def chord (x y : V) (r : ℝ) : V := ((1+r)/2) • x + ((1-r)/2) • y

theorem chord_avg {U : Set V} (h : x ∈ averages U n) (d : y ∈ averages U n)
    (m : r ∈ averages signs k) : chord x y r ∈ averages U (n+k) := by
  induction k generalizing r with
  | zero =>
    have a : |r| = 1 := m
    rcases le_total 0 r with l|l
    · rw [abs_of_nonneg l] at a
      subst r
      rw [chord]
      norm_num
      exact h
    rw [abs_of_nonpos l] at a
    rw [show r = -1 by linarith,chord]
    norm_num
    exact d
  | succ k ih =>
    rw [averages] at m
    obtain ⟨a,b,c,e,rfl⟩ := m
    rw [← Nat.add_assoc,averages]
    exact ⟨_,ih b,_,ih e,by unfold chord halfSum; module⟩

theorem chord_error (h : ‖x‖ ≤ 1) (d : ‖y‖ ≤ 1) (r t : ℝ) :
    ‖(t • x + (1-t) • y) - chord x y r‖ ≤ |(2*t-1)-r| := by
  have u : ‖x-y‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  rw [show t • x + (1-t) • y - chord x y r = ((2*t-1-r)/2) • (x-y) by
    unfold chord; module,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith [abs_nonneg (2*t-1-r),mul_le_mul_of_nonneg_left u (abs_nonneg (2*t-1-r))]

theorem blend_error (p : 0 ≤ t) (q : t ≤ 1) (a : ‖x-z‖ < ε) (b : ‖y-w‖ < ε) :
    ‖(t • x + (1-t) • y) - (t • z + (1-t) • w)‖ < ε := by
  rw [show t • x + (1-t) • y - (t • z + (1-t) • w) =
    t • (x-z) + (1-t) • (y-w) by module]
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg p,abs_of_nonneg (sub_nonneg.mpr q)]
  rcases p.eq_or_lt with e|e
  · simpa [← e] using b
  linarith [mul_lt_mul_of_pos_left a e,mul_le_mul_of_nonneg_left b.le (sub_nonneg.mpr q)]

theorem combine_avg (p : 0 ≤ t) (q : t ≤ 1)
    (a : ‖x-z‖ < ε) (b : ‖y-w‖ < ε)
    (h : z ∈ averages (atoms V) n) (d : w ∈ averages (atoms V) n)
    (u : ∀ t : ℝ, |t| ≤ 1 → ∃ r ∈ averages signs k, |t-r| < ε) :
    ∃ g ∈ averages (atoms V) (n+k), ‖(t • x + (1-t) • y) - g‖ < ε+ε := by
  obtain ⟨r,m,l⟩ := u (2*t-1) (by rw [abs_le]; constructor <;> linarith)
  exact ⟨_,chord_avg h d m,(norm_sub_le_norm_sub_add_norm_sub _ (t • z + (1-t) • w) _).trans_lt
    (add_lt_add (blend_error p q a b) ((chord_error (avg_bound h) (avg_bound d) r t).trans_lt l))⟩

end
end InfiniteFamilies.Coordinate.OrderedPairs
