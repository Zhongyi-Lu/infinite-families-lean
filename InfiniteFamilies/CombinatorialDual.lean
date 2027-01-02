import InfiniteFamilies.SingleSupport
import InfiniteFamilies.CoordinateComplete
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Banach

/-! The full real continuous dual of a combinatorial Banach space. -/
namespace InfiniteFamilies.Dual
open Coordinate Finset Filter Topology
open scoped Classical lp
noncomputable section

abbrev Family := Set (Finset ℕ)
abbrev Vec := ℕ →₀ ℝ
def basis (i : ℕ) : Vec := Finsupp.single i 1

def LocalSize (F : Family) : Prop :=
  ∀ i : ℕ, ∃ m : ℕ, ∀ s ∈ F, i ∈ s → s.card ≤ m

variable {F : Family}

abbrev X (hf : FullCover F) := Space hf Set.univ
abbrev Star (hf : FullCover F) := X hf →L[ℝ] ℝ

def realize (hf : FullCover F) : Vec →ₗ[ℝ] X hf where
  toFun x := Space.make hf (x := x) (Space.finite_mem
    (fun _ hi => (hi (Set.mem_univ _)).elim) (s := x.support)
    fun _ hi => Finsupp.notMem_support_iff.mp hi)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def OneSaturated (hf : FullCover F) : Prop :=
  ∀ Y : Submodule ℝ (Star hf), IsClosed (Y : Set (Star hf)) → ¬ Module.Finite ℝ Y →
    ∃ Z : Submodule ℝ Y, IsClosed (Z : Set Y) ∧ Nonempty (ℓ¹(ℕ, ℝ) ≃L[ℝ] Z)

end
end InfiniteFamilies.Dual
