import InfiniteFamilies.DualPasting
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Combination

/-! Signed maximal faces in a finite restriction. The ambient coefficient space
has the product topology. No topological statement here concerns the full dual. -/
namespace InfiniteFamilies.Coordinate.Boundary
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {F : Set (Finset ℕ)} {hf : FullCover F} {s t : Finset ℕ} {i j n : ℕ}

variable {a v : ℕ → ℝ}

def Vertex (F : Set (Finset ℕ)) (s : Finset ℕ) (v : ℕ → ℝ) :=
  ∃ t ⊆ s, t ∈ F ∧ (∀ u ⊆ s, u ∈ F → t ⊆ u → u = t) ∧
    ∀ i, |v i| = if i ∈ t then 1 else 0

def word (s : Finset ℕ) (b : ↥s → Fin 3) (i : ℕ) : ℝ :=
  if h : i ∈ s then if b ⟨i,h⟩ = 0 then 0 else if b ⟨i,h⟩ = 1 then 1 else -1
  else 0

def vertices (F : Set (Finset ℕ)) (s : Finset ℕ) :=
  (univ.image (word s)).filter (Vertex F s)

theorem vertices_card (F : Set (Finset ℕ)) (s : Finset ℕ) :
    (vertices F s).card ≤ 3^s.card := by
  refine (card_le_card (filter_subset _ _)).trans (card_image_le.trans ?_)
  simp

theorem mem_vertices : v ∈ vertices F s ↔ Vertex F s v := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨t,d,_,_,b⟩ := h
  let f := fun i : ↥s => if v i.val = 0 then (0 : Fin 3) else if v i.val = 1 then 1 else 2
  refine mem_image.mpr ⟨f,mem_univ _,funext fun i => ?_⟩
  by_cases e : i ∈ t
  · have z : |v i| = 1 := by simpa [e] using b i
    have p := d e
    rcases le_total 0 (v i) with m|m
    · rw [abs_of_nonneg m] at z
      simp [word,p,f,z]
    rw [abs_of_nonpos m] at z
    have g : v i = -1 := by linarith
    simp [word,p,f,g]
    norm_num
  have z : v i = 0 := abs_eq_zero.mp (by simpa [e] using b i)
  by_cases m : i ∈ s <;> simp [word,m,f,z]

theorem Vertex.outside (a : Vertex F s v) (h : i ∉ s) : v i = 0 := by
  obtain ⟨t,b,_,_,g⟩ := a
  exact abs_eq_zero.mp (by simpa [show i ∉ t from fun m => h (b m)] using g i)

theorem Vertex.local_ball (a : Vertex F s v) : LocalBall F s v := by
  obtain ⟨t,b,m,_,g⟩ := a
  intro x
  refine ⟨t,b,m,?_⟩
  simp only [g,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr b]
  exact le_rfl

theorem to_maximal (m : t ∈ F) (b : t ⊆ s) :
    ∃ u ⊆ s, u ∈ F ∧ t ⊆ u ∧ ∀ v ⊆ s, v ∈ F → u ⊆ v → v = u := by
  let K := s.powerset.filter fun u => u ∈ F ∧ t ⊆ u
  have a : t ∈ K := mem_filter.mpr ⟨mem_powerset.mpr b,m,Subset.refl _⟩
  obtain ⟨u,h,l⟩ := exists_max_image K card ⟨t,a⟩
  obtain ⟨d,c,z⟩ := mem_filter.mp h
  refine ⟨u,mem_powerset.mp d,c,z,fun v e r f => ?_⟩
  exact (eq_of_subset_of_card_le f (l v (mem_filter.mpr
    ⟨mem_powerset.mpr e,r,z.trans f⟩))).symm

theorem LocalBall.dominated (h : LocalBall F s a) (x : ℕ → ℝ) :
    ∃ v ∈ vertices F s, ∑ i ∈ s, x i * a i ≤ ∑ i ∈ s, x i * v i := by
  obtain ⟨t,b,m,d⟩ := h x
  obtain ⟨u,l,c,e,r⟩ := to_maximal m b
  let v := fun i => if i ∈ u then orient (x i) else 0
  have atom : Vertex F s v := ⟨u,l,c,r,fun i => by
    by_cases f : i ∈ u <;> simp [v,f,abs_orient]⟩
  refine ⟨v,mem_vertices.mpr atom,?_⟩
  have eq : ∑ i ∈ s, x i * v i = mass u x := by
    have val (i) : x i * v i = if i ∈ u then |x i| else 0 := by
      by_cases g : i ∈ u
      · simp only [v, g, ↓reduceIte]
        rw [mul_comm,orient_mul]
      simp [v,g]
    simp only [val,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr l,mass]
  rw [eq]
  refine (sum_le_sum (fun i _ => ?_)).trans (d.trans ?_)
  · rw [← abs_mul]; exact le_abs_self _
  exact sum_le_sum_of_subset_of_nonneg e fun _ _ _ => abs_nonneg _

end
end InfiniteFamilies.Coordinate.Boundary
