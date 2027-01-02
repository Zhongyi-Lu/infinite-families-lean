import InfiniteFamilies.CompactAverages
import Mathlib.Analysis.Convex.Combination

/-! A finite probability as far out as prescribed. -/

namespace InfiniteFamilies.Coordinate
open Finset Filter Topology
open scoped Classical
noncomputable section

theorem late_averages {K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    (f : ℕ → C(K, ℝ)) (bd : ∀ n x, |f n x| ≤ 1)
    (van : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 0))
    (N : ℕ) {ε : ℝ} (pe : 0 < ε) :
    ∃ (s : Finset ℕ) (b : ℕ → ℝ), (∀ i ∈ s, N ≤ i) ∧
      (∀ i ∈ s, 0 ≤ b i) ∧ ∑ i ∈ s, b i = 1 ∧ ∀ x, ∑ i ∈ s, b i * f i x ≤ ε := by
  let g := fun i => f (i+N)
  have big : Tendsto (fun i => i+N) atTop atTop :=
    tendsto_atTop.2 fun j => eventually_atTop.2 ⟨j,fun i hi => by omega⟩
  have v (x) : Tendsto (fun i => g i x) atTop (𝓝 0) := (van x).comp big
  obtain ⟨h,hh,tiny⟩ := compact_averages g 1 (fun i => bd (i+N)) v pe
  rw [convexHull_range_eq_exists_affineCombination] at hh
  obtain ⟨s,w,pos,one,eq⟩ := hh
  have inj : Set.InjOn (fun i : ℕ => i+N) (↑s : Set ℕ) :=
    fun _ _ _ _ e => Nat.add_right_cancel e
  refine ⟨s.image (· + N),fun i => w (i-N),?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    omega
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    simpa using pos j hj
  · rw [sum_image inj]
    simpa using one
  · intro x
    have le := tiny x
    rw [← eq,affineCombination_eq_linear_combination _ _ _ one,sum_apply] at le
    rw [sum_image inj]
    simpa [g] using le

end
end InfiniteFamilies.Coordinate
