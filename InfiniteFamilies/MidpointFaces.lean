import InfiniteFamilies.DualExtremes

/-! Every signed face is the midpoint of two actual extreme points. The two
convex hulls agree even before taking a closure. -/
namespace InfiniteFamilies.Coordinate.Boundary
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {F : Set (Finset ℕ)} {hf : FullCover F} {s t : Finset ℕ} {i j n : ℕ}

open BlockMeasure
variable {P : Partition} {q k : ℕ} {u r : ℕ → ℕ}

theorem vertex_pair {f : Dual.Star hf} (h : f ∈ W hf) (s : Finset ℕ) :
    ∃ u v, Vertex F s u ∧ Vertex F s v ∧
      ∀ i ∈ s, cf f i = (1/2:ℝ)*u i + (1/2:ℝ)*v i := by
  let t := s.filter (fun i => cf f i ≠ 0)
  have a : t ∈ F := support h t fun _ m => (mem_filter.mp m).2
  obtain ⟨A,d,m,sub,b⟩ := to_maximal a (filter_subset _ _)
  let r := fun (x : ℝ) (i : ℕ) => if i ∈ A then
    if cf f i = 0 then x else cf f i
    else 0
  have v (x : ℝ) (p : |x| = 1) : Vertex F s (r x) := by
    refine ⟨A,d,m,b,fun i => ?_⟩
    by_cases c : i ∈ A
    · by_cases e : cf f i = 0
      · simp [r,c,e,p]
      obtain ⟨z,_,h⟩ := h
      have g := (h i).1 (by_contra fun n => e ((h i).2 n))
      simp [r,c,e,g]
    simp [r,c]
  refine ⟨_,_,v 1 abs_one,v (-1) (by norm_num),?_⟩
  intro i hi
  by_cases e : cf f i = 0
  · by_cases c : i ∈ A <;> norm_num [r,c,e]
  have c := sub (mem_filter.mpr ⟨hi,e⟩)
  simp only [r,c,e,↓reduceIte]
  ring

theorem midpoint_extreme (p : Independent F P) {f : Dual.Star hf} (h : f ∈ W hf) :
    ∃ u ∈ extremes hf, ∃ v ∈ extremes hf, f = (1/2:ℝ) • u + (1/2:ℝ) • v := by
  choose a b z l e using fun j => vertex_pair h (P.D j)
  obtain ⟨u,d,g⟩ := p.assemble hf a (fun j => (z j).local_ball)
  obtain ⟨v,c,w⟩ := p.assemble hf b (fun j => (l j).local_ball)
  refine ⟨u,extreme (P := P) d (fun j => ⟨_,z j,g j⟩),
    v,extreme (P := P) c (fun j => ⟨_,l j,w j⟩),?_⟩
  apply cf_ext
  intro i
  obtain ⟨j,m⟩ := P.covers i
  change cf f i = (1/2:ℝ) * cf u i + (1/2:ℝ) * cf v i
  rw [g j i m,w j i m,e j i m]

theorem hull_extremes (hf : FullCover F) (p : Independent F P) :
    convexHull ℝ (extremes hf) = convexHull ℝ (W hf) := by
  refine Set.Subset.antisymm (convexHull_mono (fun _ h => extreme_signed p h))
    (convexHull_min ?_ (convex_convexHull _ _))
  intro f h
  obtain ⟨u,d,v,c,e⟩ := midpoint_extreme p h
  rw [e]
  exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ d) (subset_convexHull ℝ _ c)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

end
end InfiniteFamilies.Coordinate.Boundary
