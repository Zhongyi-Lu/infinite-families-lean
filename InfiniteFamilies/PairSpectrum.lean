import InfiniteFamilies.PairPolytopes

/-! Every sequence extreme-hull inradius occurs arbitrarily close to real c₀ in a polyhedral space with countably many extreme points. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

theorem polyhedral_spectrum (α η : ℝ) (l : 0 ≤ α) (u : α ≤ 1) (e : 0 < η) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V),
      CompleteSpace V ∧ TopologicalSpace.SeparableSpace V ∧ NearCZero V η ∧
      Polyhedral V ∧ (atoms V).Countable ∧ Profile V α := by
  obtain ⟨S,c,s,d,a,b⟩ := model_exists α η l u e
  exact ⟨X S,inferInstance,inferInstance,c,s,d,polyhedral S,a,b⟩

end
end InfiniteFamilies.Coordinate.OrderedPairs
