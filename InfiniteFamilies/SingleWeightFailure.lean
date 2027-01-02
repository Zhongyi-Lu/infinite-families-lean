import InfiniteFamilies.WeightedCoverPackets

/-! A negative answer to Problem 4.3 in the arXiv version of
Borodulin-Nadzieja and Farkas, Analytic P-ideals and Banach spaces
(arXiv:1905.13484v1, p. 9). The measures are specified by all atoms. -/

namespace InfiniteFamilies.Coordinate
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Packets
variable {φ : SubmeasureCode} {K F : Set (Finset ℕ)} {A : Set ℕ} {x : ℕ → ℝ}

open MeasureTheory

def coverMeasures (F : Set (Finset ℕ)) (τ : ℕ → ℝ) : Set (Measure ℕ) :=
  {μ | ∃ t ∈ F, ∀ i : ℕ, μ {i} = if i ∈ t then ENNReal.ofReal (τ i) else 0}

def SingleWeight (I : Set (Set ℕ)) : Prop :=
  ∃ (F : Set (Finset ℕ)) (τ : ℕ → ℝ), (∀ i, ∃ t ∈ F, i ∈ t) ∧ (∀ i, 0 < τ i) ∧
    ∀ A, A ∈ I ↔ ExhGauge (coverMeasures F τ) A

theorem measures_eq (F : Set (Finset ℕ)) {τ : ℕ → ℝ} (nn : ∀ i, 0 ≤ τ i) :
    coverMeasures F τ = rowMeasure '' (faceRows F {τ}) := by
  have atoms (t : Finset ℕ) (i : ℕ) :
      rowMeasure (fun j => if j ∈ t then τ j else 0) {i} =
        if i ∈ t then ENNReal.ofReal (τ i) else 0 := by
    rw [rowMeasure_singleton]
    split <;> simp [abs_of_nonneg (nn i)]
  ext μ
  constructor
  · rintro ⟨t,ht,e⟩
    exact ⟨_,⟨t,ht,τ,Set.mem_singleton _,rfl⟩,Measure.ext_of_singleton
      (fun i => (atoms t i).trans (e i).symm)⟩
  rintro ⟨_,⟨t,ht,w,hw,rfl⟩,rfl⟩
  rw [Set.mem_singleton_iff.mp hw]
  exact ⟨t,ht,atoms t⟩

theorem SingleWeight.represent {I : Set (Set ℕ)} (h : SingleWeight I) : ByNoCopy I := by
  obtain ⟨F,τ,_,pos,eq⟩ := h
  have e : I = {A | ExhRows (faceRows F {τ}) A} := by
    ext A
    rw [eq,measures_eq F (fun i => (pos i).le),exh_gauge_rows]
    rfl
  rw [e]
  exact weighted_rep _ _

end Packets

end
end InfiniteFamilies.Coordinate
