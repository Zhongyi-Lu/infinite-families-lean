import InfiniteFamilies.PairRealization
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Data.Set.Finite.Powerset

/-! Finitely many supporting functionals suffice on a convex hull of a finite set. Apply this to the old block norms. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def contact (D : Set V) (f : V →L[ℝ] ℝ) := {x ∈ D | f x = 1}

theorem upper_eval {f : V →L[ℝ] ℝ} (m : ‖f‖ ≤ 1) (x : V) : f x ≤ ‖x‖ := by
  calc
    f x ≤ ‖f x‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
    _ ≤ ‖x‖ := mul_le_of_le_one_left (norm_nonneg _) m

theorem transfer_contact {D : Set V} (d : ∀ x ∈ D, ‖x‖ ≤ 1)
    {f g : V →L[ℝ] ℝ} (m : ‖f‖ ≤ 1) (e : contact D f = contact D g)
    {x : V} (b : x ∈ convexHull ℝ D) (h : f x = 1) : g x = 1 := by
  let K := {y : V | f y ≤ 1 ∧ (f y = 1 → g y = 1)}
  have u : D ⊆ K := by
    intro y l
    refine ⟨(upper_eval m _).trans (d y l),fun v => ?_⟩
    have a : y ∈ contact D g := e ▸ (show y ∈ contact D f from ⟨l,v⟩)
    exact a.2
  have c : Convex ℝ K := by
    rintro y ⟨p,q⟩ z ⟨s,t⟩ a b ha hb hab
    change f _ ≤ 1 ∧ (f _ = 1 → g _ = 1)
    simp only [map_add,map_smul,smul_eq_mul]
    have v := mul_le_mul_of_nonneg_left p ha
    have w := mul_le_mul_of_nonneg_left s hb
    refine ⟨by linarith,fun l => ?_⟩
    have j : a * g y = a := by
      rcases ha.eq_or_lt with r|r
      · simp [← r]
      rw [q (le_antisymm p (by by_contra! k; linarith [mul_lt_mul_of_pos_left k r])),mul_one]
    have k : b * g z = b := by
      rcases hb.eq_or_lt with r|r
      · simp [← r]
      rw [t (le_antisymm s (by by_contra! k; linarith [mul_lt_mul_of_pos_left k r])),mul_one]
    rwa [j,k]
  exact (convexHull_min u c b).2 h

theorem finite_normers {D : Set V} (z : D.Finite) (d : ∀ x ∈ D, ‖x‖ ≤ 1) :
    ∃ T : Set (V →L[ℝ] ℝ), T.Finite ∧ (∀ f ∈ T, ‖f‖ ≤ 1) ∧
    ∀ x : V, ‖x‖⁻¹ • x ∈ convexHull ℝ D → ∃ f ∈ T, f x = ‖x‖ := by
  let B := {f : V →L[ℝ] ℝ | ‖f‖ ≤ 1}
  have p : Set.SurjOn (contact D) B (contact D '' B) := Set.Subset.rfl
  obtain ⟨T,u,i,h⟩ := p.exists_subset_injOn_image_eq
  have b : (contact D '' B).Finite :=
    z.powerset.subset (by rintro _ ⟨f,_,rfl⟩; exact fun _ hx => hx.1)
  refine ⟨T,Set.Finite.of_finite_image (h.symm ▸ b) i,fun _ m => u m,fun x m => ?_⟩
  obtain ⟨f,l,a⟩ := exists_dual_vector'' ℝ x
  obtain ⟨g,r,e⟩ := (show contact D f ∈ contact D '' T from h.symm ▸
    (show contact D f ∈ contact D '' B from ⟨f,l,rfl⟩))
  refine ⟨g,r,?_⟩
  by_cases w : x = 0
  · simp [w]
  have t := norm_ne_zero_iff.mpr w
  have a' : f x = ‖x‖ := by simpa using a
  have y := transfer_contact d l e.symm m (by rw [map_smul,smul_eq_mul,a',inv_mul_cancel₀ t])
  rw [map_smul,smul_eq_mul] at y
  simpa [mul_inv_cancel_left₀ t] using congrArg (fun z => ‖x‖ * z) y

theorem block_normers (S : Model) (i : ℕ) :
    ∃ T : Set (Y S →L[ℝ] ℝ), T.Finite ∧ (∀ f ∈ T, ‖f‖ ≤ 1) ∧
    ∀ x : X S, ∃ f ∈ T, f (block S i x) = ‖block S i x‖ := by
  have b : ∀ x ∈ finiteData S (S.P.D i), ‖x‖ ≤ 1 := by
    intro x h
    have m : x ∈ hull S.cover := subset_closure (subset_convexHull ℝ _ (data_signed S _ h))
    simpa [Metric.mem_closedBall] using hull_ball S.cover m
  obtain ⟨T,t,u,p⟩ := finite_normers (data_finite _ _) b
  refine ⟨T,t,u,fun x => p _ ?_⟩
  let y := block S i x
  have c : ‖‖y‖⁻¹ • y‖ ≤ 1 := by
    by_cases m : y = 0
    · simp [m]
    exact (norm_smul_inv_norm m).le
  have a := mask_data (S.P.D i) c
  change part S i (‖y‖⁻¹ • part S i (view S x)) ∈ _ at a
  rw [map_smul,part_part,ite_eq_left rfl] at a
  exact a

end
end InfiniteFamilies.Coordinate.OrderedPairs
