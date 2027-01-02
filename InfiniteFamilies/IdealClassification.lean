import InfiniteFamilies.WeightedEmbedding
import InfiniteFamilies.BanachCopy

namespace InfiniteFamilies.Coordinate
open Finset Filter Topology
open scoped Classical
noncomputable section

def ByWeights (I : Set (Set ℕ)) : Prop :=
  ∃ W, PointFinite W ∧ ∀ A : Set ℕ, A ∈ I ↔ FinWeights W A

def ByNoCopy (I : Set (Set ℕ)) : Prop :=
  ∃ (F : Set (Finset ℕ)) (hf : FullCover F), ∀ A : Set ℕ, A ∈ I ↔ ¬ HasCopy hf A

theorem ByWeights.represent {I : Set (Set ℕ)} (w : ByWeights I) : ByNoCopy I := by
  obtain ⟨W,pt,eq⟩ := w
  refine ⟨weightedFaces W,weighted_full W,fun A => ?_⟩
  rw [← contains_iff,weighted_ideal pt,eq]

end
end InfiniteFamilies.Coordinate
