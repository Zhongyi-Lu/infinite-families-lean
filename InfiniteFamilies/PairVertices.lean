import InfiniteFamilies.PairBlend

/-! A finite set of signed restrictions generates every active peak layer. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

def finiteData (S : Model) (s : Finset ℕ) : Set (Y S) :=
  {g | cf g ∈ Boundary.vertices S.F s}

theorem data_finite (S : Model) (s) : (finiteData S s).Finite := by
  apply Set.Finite.of_finite_image (f := cf) _ (fun _ _ _ _ eq => cf_ext (congrFun eq))
  exact (Boundary.vertices S.F s).finite_toSet.subset (by rintro _ ⟨x,h,rfl⟩; exact h)

theorem data_signed (S : Model) (s) : finiteData S s ⊆ W S.cover := by
  intro x h
  obtain ⟨g,m,d⟩ := realize_vertex S.cover (mem_vertices.mp h)
  exact (show g = x from cf_ext (congrFun d)) ▸ m

theorem mask_data (s : Finset ℕ) {f : Y S} (b : ‖f‖ ≤ 1) :
    mask S.cover s f ∈ convexHull ℝ (finiteData S s) := by
  let L := cf '' convexHull ℝ (finiteData S s)
  have c : Convex ℝ L := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ u v p q e
    exact ⟨_,(convex_convexHull ℝ _) hx hy p q e,rfl⟩
  have d : (↑(Boundary.vertices S.F s) : Set (ℕ → ℝ)) ⊆ L := by
    intro v h
    obtain ⟨g,_,e⟩ := realize_vertex S.cover (mem_vertices.mp h)
    exact ⟨g,subset_convexHull ℝ _ (show cf g ∈ Boundary.vertices S.F s from e.symm ▸ h),e⟩
  obtain ⟨g,w,r⟩ := convexHull_min d c (local_iff_hull.mp (local_test f b s))
  have e : mask S.cover s f = g := cf_ext fun i => (cf_mask s f i).trans (congrFun r i).symm
  rwa [e]

theorem peak_mask (S : Model) (j : ℕ) (f : Y S) :
    peak S j (mask S.cover (front S.P (j+1)) f) = peak S j f := by
  apply block_ext
  intro i
  rw [peak_at,peak_at]
  by_cases h : i ≤ j
  · have e : part S i (mask S.cover (front S.P (j+1)) f) = part S i f := by
      apply part_eq.mpr
      intro k hk
      rw [cf_mask]
      simp [cut,(front_mem hk).mpr (Nat.lt_succ_of_le h)]
    rw [e]
  simp [amplitude_after (lt_of_not_ge h)]

theorem peak_hull {f : Y S} (b : ‖f‖ ≤ 1) (j : ℕ) :
    peak S j f ∈ convexHull ℝ (peak S j '' extremes S.cover) := by
  rw [← peak_mask S j f,← LinearMap.image_convexHull, hull_extremes S.cover S.independent]
  exact ⟨_,convexHull_mono (data_signed S _) (mask_data _ b),rfl⟩

theorem atom_in {U : Set (X S)} {x : X S} (m : x ∈ atoms (X S))
    (h : x ∈ convexHull ℝ U) (b : U ⊆ Metric.closedBall 0 1) : x ∈ U := by
  have c := convex_closedBall (0 : X S) 1
  by_contra v
  have d := (c.mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp m).2
  apply d
  refine convexHull_mono ?_ h
  exact fun y hy => ⟨b hy,fun e => v ((Set.mem_singleton_iff.mp e) ▸ hy)⟩

theorem peak_finite (l : S.start ≤ j) : (peak S j '' extremes S.cover).Finite := by
  refine ((data_finite S (front S.P (j+1))).image (peak S j)).subset ?_
  rintro _ ⟨x,h,rfl⟩
  refine atom_in (peak_extreme h l) ?_ ?_
  · rw [← LinearMap.image_convexHull]
    exact ⟨_,mask_data _ (by simpa [Metric.mem_closedBall] using h.1),peak_mask S j x⟩
  rintro _ ⟨f,m,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  obtain ⟨u,d,v,c,e⟩ := midpoint_extreme S.independent (data_signed S _ m)
  have b : ‖f‖ ≤ 1 := by
    rw [← dist_zero_right,← Metric.mem_closedBall,e]
    exact convex_closedBall (0 : Y S) 1 d.1 c.1
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  exact (peak_bound _ _).trans b

theorem peak_atom_form {x : X S} {f : Y S} (m : x ∈ atoms (X S))
    (l : S.start ≤ j) (b : ‖f‖ ≤ 1) (e : peak S j f = x) :
    x ∈ peak S j '' extremes S.cover := by
  subst x
  refine atom_in m (peak_hull b j) ?_
  rintro _ ⟨g,u,rfl⟩
  exact (peak_extreme u l).1

end
end InfiniteFamilies.Coordinate.OrderedPairs
