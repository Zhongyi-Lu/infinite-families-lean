import InfiniteFamilies.IdealClassification
import Mathlib.MeasureTheory.Measure.Dirac.Basic

namespace InfiniteFamilies.Coordinate
open Finset Filter Topology
open scoped Classical
noncomputable section

open MeasureTheory
open scoped ENNReal

def gauge (D : Set (Measure ℕ)) (A : Set ℕ) : ℝ≥0∞ := ⨆ μ ∈ D, μ A

def rowMeasure (w : ℕ → ℝ) : Measure ℕ :=
  Measure.sum fun i => ENNReal.ofReal |w i| • Measure.dirac i

theorem rowMeasure_singleton (w : ℕ → ℝ) (i : ℕ) :
    rowMeasure w {i} = ENNReal.ofReal |w i| := by
  rw [rowMeasure,Measure.sum_apply _ (measurableSet_singleton i)]
  simp [Set.indicator,tsum_ite_eq]

theorem measure_finset (μ : Measure ℕ) (s : Finset ℕ) :
    μ (s : Set ℕ) = ∑ i ∈ s, μ {i} := by
  have eq : (s : Set ℕ) = ⋃ i ∈ s, ({i} : Set ℕ) := by ext; simp
  rw [eq]
  exact measure_biUnion_finset (f := fun i => ({i} : Set ℕ))
    (fun _ _ _ _ h => Set.disjoint_singleton.mpr h) (fun _ _ => measurableSet_singleton _)

theorem rowMeasure_finset (w : ℕ → ℝ) (s : Finset ℕ) :
    rowMeasure w (s : Set ℕ) = ENNReal.ofReal (mass s w) := by
  rw [measure_finset,mass,ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  exact sum_congr rfl fun _ _ => rowMeasure_singleton _ _

theorem gauge_le_iff {D : Set (Measure ℕ)} {c : ℝ≥0∞} :
    gauge D A ≤ c ↔ ∀ μ ∈ D, ∀ s : Finset ℕ, (s : Set ℕ) ⊆ A → μ (s : Set ℕ) ≤ c := by
  constructor
  · intro le μ h s sub
    exact (measure_mono sub).trans ((le_iSup₂ (f := fun μ _ => μ A) μ h).trans le)
  · intro bound
    refine iSup₂_le fun μ h => ?_
    let s (n : ℕ) := (range n).filter (· ∈ A)
    have inc : Monotone (fun n => (s n : Set ℕ)) := by
      intro m n le i hi
      obtain ⟨lo,yes⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp lo).trans_le le),yes⟩
    have eq : (⋃ n, (s n : Set ℕ)) = A := by
      ext i
      rw [Set.mem_iUnion]
      exact ⟨fun ⟨_,hi⟩ => (mem_filter.mp hi).2,fun hi =>
        ⟨i+1,mem_filter.mpr ⟨mem_range.mpr i.lt_succ_self,hi⟩⟩⟩
    have lim := tendsto_measure_iUnion_atTop (μ := μ) inc
    rw [eq] at lim
    exact le_of_tendsto lim (Eventually.of_forall fun n =>
      bound μ h (s n) fun _ hi => (mem_filter.mp hi).2)

end
end InfiniteFamilies.Coordinate
