import InfiniteFamilies.ColorRadius

/-! Contractive coordinate masks and compact sets of finite restrictions. -/
namespace InfiniteFamilies.Coordinate.SequenceHull
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections
variable {F : Set (Finset ℕ)} {hf : FullCover F} {P : Partition} {s : Finset ℕ}
variable {f g h : Dual.Star hf} {i j n k : ℕ} {r α c : ℝ}
variable {ε : ℝ}

theorem cut_bound (f : Dual.Star hf) (s : Finset ℕ) :
    Control hf (cut s (cf f)) ‖f‖ := by
  apply (control f).mono _ le_rfl
  intro i
  by_cases h : i ∈ s <;> simp [cut,h]

def mask (hf : FullCover F) (s : Finset ℕ) : Dual.Star hf →ₗ[ℝ] Dual.Star hf where
  toFun f := functional (cut_bound f s)
  map_add' f g := by
    apply cf_ext
    intro i
    change cf (functional (cut_bound (f+g) s)) i =
      cf (functional (cut_bound f s)) i + cf (functional (cut_bound g s)) i
    rw [cf_functional,cf_functional,cf_functional]
    by_cases h : i ∈ s <;> simp [cut,h,cf]
  map_smul' r f := by
    apply cf_ext
    intro i
    change cf (functional (cut_bound (r • f) s)) i = r * cf (functional (cut_bound f s)) i
    rw [cf_functional,cf_functional]
    by_cases h : i ∈ s <;> simp [cut,h,cf]

theorem cf_mask (s) (f : Dual.Star hf) (i) : cf (mask hf s f) i = cut s (cf f) i :=
  cf_functional _ i

theorem mask_le (s) (f : Dual.Star hf) : ‖mask hf s f‖ ≤ ‖f‖ := by
  refine op_le (norm_nonneg _) ?_
  rw [funext (cf_mask s f)]
  exact cut_bound f s

theorem mask_eq (h : agrees s f g) : mask hf s f = mask hf s g := by
  apply cf_ext
  intro i
  rw [cf_mask,cf_mask]
  by_cases m : i ∈ s
  · simp [cut,m,h i m]
  simp [cut,m]

theorem compact_cover (hf : FullCover F) (s : Finset ℕ) :
    ∃ K : Set (Dual.Star hf), IsCompact K ∧ K ⊆ hull hf ∧
      ∀ f : Dual.Star hf, ‖f‖ ≤ 1 → mask hf s f ∈ K := by
  let R := {g : Dual.Star hf | cf g ∈ vertices F s}
  have b : R.Finite := by
    apply Set.Finite.of_finite_image (f := cf) _ (fun _ _ _ _ eq => cf_ext (congrFun eq))
    exact (vertices F s).finite_toSet.subset (by rintro _ ⟨x,h,rfl⟩; exact h)
  have t : R ⊆ W hf := by
    intro x h
    obtain ⟨g,m,d⟩ := realize_vertex hf (mem_vertices.mp h)
    exact (show g = x from cf_ext (congrFun d)) ▸ m
  refine ⟨convexHull ℝ R,b.isCompact_convexHull ℝ,(convexHull_mono t).trans subset_closure,
    fun f m => ?_⟩
  let L := cf '' convexHull ℝ R
  have c : Convex ℝ L := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ u v p q e
    exact ⟨_,(convex_convexHull ℝ _) hx hy p q e,rfl⟩
  have d : (↑(vertices F s) : Set (ℕ → ℝ)) ⊆ L := by
    intro v h
    obtain ⟨g,_,e⟩ := realize_vertex hf (mem_vertices.mp h)
    exact ⟨g,subset_convexHull ℝ _ (show cf g ∈ vertices F s from e.symm ▸ h),e⟩
  obtain ⟨g,w,r⟩ := convexHull_min d c (local_iff_hull.mp (local_test f m s))
  have e : mask hf s f = g := cf_ext fun i => (cf_mask s f i).trans (congrFun r i).symm
  rwa [e]

end
end InfiniteFamilies.Coordinate.SequenceHull
