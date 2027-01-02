import InfiniteFamilies.MidpointClosure

/-! Dyadic averages of signed faces with a common depth across the blocks. -/
namespace InfiniteFamilies.Coordinate.Sections
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure
variable {F : Set (Finset ℕ)} {hf : FullCover F} {P : Partition} {s : Finset ℕ}
variable {f g h : Dual.Star hf} {i j n k : ℕ} {r α c : ℝ}

def stage (hf : FullCover F) : ℕ → Set (Dual.Star hf)
  | 0 => W hf
  | n+1 => {z | ∃ x ∈ stage hf n, ∃ y ∈ stage hf n, z = halfSum x y}

def total (hf : FullCover F) := ⋃ n, stage hf n

def hull (hf : FullCover F) := closure (convexHull ℝ (W hf))

theorem stage_mono (hf : FullCover F) : Monotone (stage hf) := by
  apply monotone_nat_of_le_succ
  intro n x m
  rw [stage]
  exact ⟨x,m,x,m,by unfold halfSum; module⟩

theorem total_mid (a : f ∈ total hf) (b : g ∈ total hf) : halfSum f g ∈ total hf := by
  obtain ⟨i,l⟩ := Set.mem_iUnion.mp a
  obtain ⟨j,r⟩ := Set.mem_iUnion.mp b
  refine Set.mem_iUnion.mpr ⟨max i j + 1,?_⟩
  rw [stage]
  exact ⟨f,stage_mono _ (le_max_left _ _) l,g,stage_mono _ (le_max_right _ _) r,rfl⟩

theorem stage_sub (hf : FullCover F) (n) : stage hf n ⊆ convexHull ℝ (W hf) := by
  induction n with
  | zero => exact subset_convexHull ℝ _
  | succ n ih =>
    rw [stage]
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact (convex_convexHull ℝ _) (ih hx) (ih hy)
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num) (by norm_num)

theorem hull_eq (hf : FullCover F) : hull hf = closure (total hf) := by
  apply Set.Subset.antisymm
  · apply closure_minimal _ isClosed_closure
    exact convexHull_min (fun x m => subset_closure (Set.mem_iUnion.mpr ⟨0,m⟩))
      (convex_closure (fun _ a _ b => total_mid a b))
  exact closure_mono (Set.iUnion_subset (stage_sub hf))

theorem stage_support (m : f ∈ W hf) (h : cf f i ≠ 0) : |cf f i| = 1 := by
  obtain ⟨A,_,p⟩ := m
  by_cases b : i ∈ bits A
  · exact (p i).1 b
  exact False.elim (h ((p i).2 b))

theorem paste_stage (p : Independent F P) (a : ℕ → Dual.Star hf)
    (m : ∀ j, a j ∈ stage hf n) :
    ∃ f ∈ stage hf n, ∀ j, ∀ i ∈ P.D j, cf f i = cf (a j) i := by
  induction n generalizing a with
  | zero =>
    let y := fun i => cf (a (slot P i)) i
    have d : Face F {i | y i ≠ 0} := by
      intro s h
      apply p
      intro j
      apply support (m j)
      intro i hi
      have r : y i ≠ 0 := h (mem_inter.mp hi).2
      unfold y at r
      rwa [slot_eq (mem_inter.mp hi).1] at r
    obtain ⟨f,b,c⟩ := signed hf d fun i h => stage_support (m _) h
    exact ⟨f,b,fun j i hi => by rw [c]; simp [y,slot_eq hi]⟩
  | succ n ih =>
    simp only [stage] at m
    choose x hx y hy e using m
    obtain ⟨u,r,l⟩ := ih x hx
    obtain ⟨v,t,k⟩ := ih y hy
    rw [stage]
    refine ⟨_,⟨u,r,v,t,rfl⟩,fun j i hi => ?_⟩
    rw [e j]
    change (1/2:ℝ)*cf u i + (1/2:ℝ)*cf v i = (1/2:ℝ)*cf (x j) i + (1/2:ℝ)*cf (y j) i
    rw [l j i hi,k j i hi]

end
end InfiniteFamilies.Coordinate.Sections
