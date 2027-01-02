import InfiniteFamilies.BinaryLayers

/-! A local dual vector on a finite restriction is represented by a global convex combination. -/
namespace InfiniteFamilies.Coordinate.Sections
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure
variable {F : Set (Finset ℕ)} {hf : FullCover F} {P : Partition} {s : Finset ℕ}
variable {f g h : Dual.Star hf} {i j n k : ℕ} {r α c : ℝ}

def agrees (s : Finset ℕ) (f g : Dual.Star hf) := ∀ i ∈ s, cf f i = cf g i

theorem realize_vertex {v : ℕ → ℝ} (hf : FullCover F) (m : Vertex F s v) :
    ∃ g ∈ W hf, cf g = v := by
  obtain ⟨A,_,h,_,b⟩ := m
  have r (i) (k : v i ≠ 0) : i ∈ A := by
    by_contra z
    exact k (abs_eq_zero.mp (by simpa [z] using b i))
  obtain ⟨g,w,e⟩ := signed hf (a := v)
    (fun t l => hf.2 _ h _ (fun i hi => r i (l hi))) fun i k => by simpa [r i k] using b i
  exact ⟨g,w,funext e⟩

theorem zero_signed (hf : FullCover F) : (0 : Dual.Star hf) ∈ W hf := by
  obtain ⟨x,m,h⟩ := signed hf (a := fun _ => 0)
    (fun t e => hf.2 _ (hf.1 0) _ (fun i hi => False.elim (e hi rfl)))
    (by simp)
  have e : x = 0 := cf_ext h
  exact e ▸ m

theorem hull_ball (hf : FullCover F) : hull hf ⊆ Metric.closedBall (0 : Dual.Star hf) 1 :=
  closure_minimal (convexHull_min (W_ball hf) (convex_closedBall _ _)) Metric.isClosed_closedBall

theorem zero_hull (hf : FullCover F) : (0 : Dual.Star hf) ∈ hull hf :=
  subset_closure (subset_convexHull ℝ _ (zero_signed hf))

theorem one_norm (hf : FullCover F) : ∃ f : Dual.Star hf, ‖f‖ = 1 := by
  let a := fun i : ℕ => if i = 0 then (1:ℝ) else 0
  have d : Face F {i | a i ≠ 0} := by
    intro t m
    apply hf.2 _ (hf.1 0)
    intro i hi
    have z : a i ≠ 0 := m hi
    simpa [a] using z
  obtain ⟨f,w,e⟩ := signed hf d (by simp [a])
  have t := cf_le f 0
  rw [e] at t
  exact ⟨f,le_antisymm (by simpa [Metric.mem_closedBall] using W_ball hf w)
    (by simpa [a] using t)⟩

end
end InfiniteFamilies.Coordinate.Sections
