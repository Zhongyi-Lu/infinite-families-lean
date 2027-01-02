import InfiniteFamilies.StarFunctional

/-! A finite linear combination of boundary functionals misses every hand
disjoint from a bounded number of vertices per level. -/
namespace InfiniteFamilies.Coordinate.StarBoundary
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {n i j : ℕ} {s t : Finset ℕ}

def unit (i : ℕ) : X := Dual.realize cover (Dual.basis i)

theorem unit_val (i j) : (unit i).val j = if i = j then 1 else 0 := by
  change Dual.basis i j = _
  simp [Dual.basis,Finsupp.single_apply,eq_comm]

theorem center_unit (i) : center (unit i) = 1/2 := by
  change (∑' j, (unit i).val j) / 2 = _
  simp [unit_val]

def W : Set Y :=
  {f | ∃ a ∈ closure (plot family), ∀ i,
    (i ∈ bits a → |f (unit i)| = 1) ∧ (i ∉ bits a → f (unit i) = 0)}

def Miss (f : Y) :=
  ∃ k : ℕ, ∀ n, ∃ t : Finset ℕ, t.card ≤ k ∧
    ∀ s ∈ cards n, Disjoint s t → f (unit (code n s)) = 0

theorem misses (f : Y) (h : f ∈ W) : Miss f := by
  obtain ⟨a,cl,g⟩ := h
  refine ⟨1,fun n => ?_⟩
  let E := ((cards n).image (code n)).filter (· ∈ bits a)
  have m : E ∈ family := (plot_iff cover _).mp cl E fun _ hi => (mem_filter.mp hi).2
  obtain ⟨j,hj⟩ := m n
  refine ⟨{j},by simp,fun s hs d => (g _).2 fun i => ?_⟩
  have b := hj (code n s) (mem_filter.mpr ⟨mem_image_of_mem _ hs,i⟩) (level_code n s)
  rw [hand_code hs] at b
  exact disjoint_left.mp d b (mem_singleton_self _)

theorem span_misses (f : Y) (h : f ∈ Submodule.span ℝ W) : Miss f := by
  induction h using Submodule.span_induction with
  | mem x hx => exact misses x hx
  | zero => exact ⟨0,fun n => ⟨∅,by simp,fun s _ _ => rfl⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨k,g⟩ := hx
    obtain ⟨l,r⟩ := hy
    refine ⟨k+l,fun n => ?_⟩
    obtain ⟨s,p,a⟩ := g n
    obtain ⟨t,q,b⟩ := r n
    refine ⟨s ∪ t,(card_union_le _ _).trans (Nat.add_le_add p q),fun u hu d => ?_⟩
    obtain ⟨ds,dt⟩ := disjoint_union_right.mp d
    change x _ + y _ = _
    rw [a _ hu ds,b _ hu dt,add_zero]
  | smul c x _ hx =>
    obtain ⟨k,g⟩ := hx
    refine ⟨k,fun n => ?_⟩
    obtain ⟨s,p,a⟩ := g n
    refine ⟨s,p,fun u hu d => ?_⟩
    change c * x _ = _
    rw [a _ hu d,mul_zero]

end
end InfiniteFamilies.Coordinate.StarBoundary
