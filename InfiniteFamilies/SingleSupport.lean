import InfiniteFamilies.DeltaRoot
import InfiniteFamilies.BanachCopy

namespace InfiniteFamilies.Coordinate
open Finset
open scoped Classical
noncomputable section
def bits (x : Branch) := {i | x i = true}

theorem bits_indicator (A : Set ℕ) : bits A.boolIndicator = A :=
  Set.preimage_boolIndicator_true A
variable {F D : Set (Finset ℕ)} {w : ℕ → ℝ} {m : ℕ}

def plot (F : Set (Finset ℕ)) : Set Branch := {x | ∃ t ∈ F, bits x = (t : Set ℕ)}

theorem plot_iff (hf : FullCover F) (a : Branch) :
    a ∈ closure (plot F) ↔ ∀ s : Finset ℕ, (s : Set ℕ) ⊆ bits a → s ∈ F := by
  constructor
  · intro ha s sub
    obtain ⟨b,⟨t,ht,e⟩,eq⟩ := closure_iff_finite_agreement.mp ha _ s.finite_toSet
    apply hf.2 _ ht
    intro i hi
    change i ∈ (t : Set ℕ)
    rw [← e]
    exact (eq i hi).trans (sub hi)
  · intro h
    apply closure_iff_finite_agreement.mpr
    intro s hs
    obtain ⟨t,eq⟩ := (hs.inter_of_left (bits a)).exists_finset_coe
    have mem := h t (by rw [eq]; exact Set.inter_subset_right)
    refine ⟨(t : Set ℕ).boolIndicator,⟨t,mem,bits_indicator _⟩,fun i hi => ?_⟩
    rw [Bool.eq_iff_iff,← Set.mem_iff_boolIndicator,eq,Set.mem_inter_iff,and_iff_right hi]
    rfl

end
end InfiniteFamilies.Coordinate
