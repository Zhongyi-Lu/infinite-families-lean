import InfiniteFamilies.ExtremeDeletion

/-! Failure of the lambda-property at the half-sum functional, using
the actual extreme points of the continuous dual unit ball. -/
namespace InfiniteFamilies.Coordinate.StarBoundary
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {n i j : ℕ} {s t : Finset ℕ}

theorem extreme_misses {f : Y} (h : f ∈ ball.extremePoints ℝ) : Miss f := by
  refine ⟨1,fun n => ?_⟩
  let E := ((cards n).image (code n)).filter (fun i => f (unit i) ≠ 0)
  have m : E ∈ family := support_face h fun _ hi => (mem_filter.mp hi).2
  obtain ⟨j,hj⟩ := m n
  refine ⟨{j},by simp,fun s hs d => ?_⟩
  by_contra ne
  have a := hj (code n s) (mem_filter.mpr ⟨mem_image_of_mem _ hs,ne⟩) (level_code n s)
  rw [hand_code hs] at a
  exact disjoint_left.mp d a (mem_singleton_self _)

theorem no_extreme_component (f : Y) (h : f ∈ ball.extremePoints ℝ)
    (g : Y) (hg : g ∈ ball) (a : ℝ) (p : 0 < a) (l : a ≤ 1) :
    center ≠ a • f + (1-a) • g := by
  intro e
  obtain ⟨k,t⟩ := extreme_misses h
  have m : Miss (a • f) := by
    refine ⟨k,fun n => ?_⟩
    obtain ⟨s,c,r⟩ := t n
    refine ⟨s,c,fun u hu d => ?_⟩
    change a * f _ = 0
    rw [r _ hu d,mul_zero]
  have z := obstruction _ m
  rw [e,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr l)] at z
  linarith [mul_le_mul_of_nonneg_left ((mem_ball _).mp hg) (sub_nonneg.mpr l)]

theorem lambda_failure :
    ¬ ∀ x ∈ ball, ∃ f ∈ ball.extremePoints ℝ, ∃ g ∈ ball,
      ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ x = a • f + (1-a) • g := by
  intro h
  obtain ⟨f,hf,g,hg,a,p,l,e⟩ := h center ((mem_ball _).mpr center_le)
  exact no_extreme_component f hf g hg a p l e

end
end InfiniteFamilies.Coordinate.StarBoundary
