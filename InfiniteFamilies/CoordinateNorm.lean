import InfiniteFamilies.CoordinateSpace
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
Real combinatorial spaces as normed spaces. The norm is the supremum
of the finite test masses. All vectors have norm-convergent truncations.
-/

namespace InfiniteFamilies.Coordinate

open Finset Filter Topology
open scoped Classical
noncomputable section
variable {α : Type*} {F : Set (Finset α)} {H : Set α} {x y : α → ℝ}

theorem mass_add (s : Finset α) (x y : α → ℝ) :
    mass s (x+y) ≤ mass s x + mass s y := by
  unfold mass
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_add_le _ _

theorem mass_smul (s : Finset α) (c : ℝ) (x : α → ℝ) :
    mass s (c • x) = |c| * mass s x := by
  simp only [mass,Pi.smul_apply,smul_eq_mul,abs_mul,mul_sum]

theorem Exhausts.add (hx : Exhausts F x) (hy : Exhausts F y) : Exhausts F (x+y) := by
  intro ε e
  obtain ⟨s,hs⟩ := hx (ε/2) (by positivity)
  obtain ⟨t,ht⟩ := hy (ε/2) (by positivity)
  refine ⟨s ∪ t,fun r hr dis => ?_⟩
  rw [disjoint_union_right] at dis
  exact (mass_add _ _ _).trans (by linarith [hs _ hr dis.1,ht _ hr dis.2])

theorem Exhausts.smul (hx : Exhausts F x) (c : ℝ) : Exhausts F (c • x) := by
  intro ε e
  obtain ⟨s,hs⟩ := hx (ε/(|c|+1)) (by positivity)
  refine ⟨s,fun r hr dis => ?_⟩
  rw [mass_smul]
  linarith [(le_div_iff₀' (by positivity : 0 < |c|+1)).mp (hs _ hr dis), mass_nonneg r x]

def supported (F : Set (Finset α)) (H : Set α) : Submodule ℝ (α → ℝ) where
  carrier := {x | InSubspace F H x}
  zero_mem' := ⟨fun _ _ => rfl,fun _ e => ⟨∅,fun _ _ _ => by simpa [mass] using e.le⟩⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨fun i hi => by simp [hx.1 i hi,hy.1 i hi],hx.2.add hy.2⟩
  smul_mem' := by
    intro c x hx
    exact ⟨fun i hi => by simp [hx.1 i hi],hx.2.smul c⟩

/-- Use a new type so the product topology does not leak into the norm. -/
def Space {α : Type*} {F : Set (Finset α)} (_hf : FullCover F) (H : Set α) :=
  ↥(supported F H)

namespace Space
variable {hf : FullCover F}

instance group : AddCommGroup (Space hf H) := inferInstanceAs (AddCommGroup ↥(supported F H))
instance moduleReal : Module ℝ (Space hf H) := inferInstanceAs (Module ℝ ↥(supported F H))

def make (hf : FullCover F) {x : α → ℝ} (hx : InSubspace F H x) : Space hf H :=
  (⟨x,hx⟩ : ↥(supported F H))

def val (u : Space hf H) : α → ℝ := Subtype.val (u : ↥(supported F H))

theorem valid (u : Space hf H) : InSubspace F H u.val := (u : ↥(supported F H)).property

theorem ext {u v : Space hf H} (eq : ∀ i, u.val i = v.val i) : u = v :=
  Subtype.ext (funext eq)

theorem val_add (u v : Space hf H) : (u+v).val = u.val + v.val := rfl
theorem val_smul (u : Space hf H) (c : ℝ) : (c • u).val = c • u.val := rfl
theorem val_sub (u v : Space hf H) : (u-v).val = u.val - v.val := rfl

instance norm : Norm (Space hf H) := ⟨fun u => sSup {a | ∃ s ∈ F, mass s u.val = a}⟩

theorem below (u : Space hf H) : Below F u.val ‖u‖ := by
  obtain ⟨b,bd⟩ := exhausts_bounded hf u.valid.2
  intro s hs
  apply le_csSup _ (show mass s u.val ∈ {a | ∃ t ∈ F, mass t u.val = a} from ⟨s,hs,rfl⟩)
  refine ⟨b,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact bd _ ht

variable [Nonempty α]

theorem norm_le_iff (u : Space hf H) (b : ℝ) : ‖u‖ ≤ b ↔ Below F u.val b := by
  refine ⟨fun h s hs => (u.below _ hs).trans h,fun h => ?_⟩
  obtain ⟨i⟩ := ‹Nonempty α›
  change sSup {a | ∃ s ∈ F, mass s u.val = a} ≤ b
  refine csSup_le ⟨_,{i},hf.1 i,rfl⟩ ?_
  rintro _ ⟨s,hs,rfl⟩
  exact h s hs

omit [Nonempty α] in
theorem coord_le (u : Space hf H) (i : α) : |u.val i| ≤ ‖u‖ := by
  simpa [mass] using u.below _ (hf.1 i)

private theorem nonneg (u : Space hf H) : 0 ≤ ‖u‖ := by
  obtain ⟨i⟩ := ‹Nonempty α›
  exact (abs_nonneg _).trans (u.coord_le i)

private theorem core : NormedSpace.Core ℝ (Space hf H) where
  norm_nonneg := nonneg
  norm_smul c u := by
    rw [Real.norm_eq_abs]
    apply le_antisymm
    · rw [norm_le_iff,val_smul]
      intro s hs
      rw [mass_smul]
      exact mul_le_mul_of_nonneg_left (u.below _ hs) (abs_nonneg _)
    · by_cases h : c = 0
      · simpa [h] using nonneg (c • u)
      rw [mul_comm,← le_div_iff₀ (abs_pos.mpr h),norm_le_iff]
      intro s hs
      rw [le_div_iff₀' (abs_pos.mpr h),← mass_smul]
      exact (c • u).below _ hs
  norm_triangle u v := by
    rw [norm_le_iff,val_add]
    exact fun s hs => (mass_add _ _ _).trans (add_le_add (u.below _ hs) (v.below _ hs))
  norm_eq_zero_iff u := by
    refine ⟨fun h => ext fun i => abs_nonpos_iff.mp ((u.coord_le i).trans h.le),?_⟩
    rintro rfl
    exact le_antisymm ((norm_le_iff _ _).mpr fun s _ => by
      change mass s 0 ≤ 0; simp [mass]) (nonneg _)

instance normed : NormedAddCommGroup (Space hf H) := .ofCore core
instance normedReal : NormedSpace ℝ (Space hf H) := .ofCore core

end Space
end
end InfiniteFamilies.Coordinate
