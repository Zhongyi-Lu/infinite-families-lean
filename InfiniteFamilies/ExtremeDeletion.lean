import InfiniteFamilies.ExtremeProduct

/-! Deleting each point of a nonface separately gives an isometry into a
finite sup product. Thus every finite piece of an extreme support is a face. -/
namespace InfiniteFamilies.Coordinate.StarBoundary
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {n i j : ℕ} {s t : Finset ℕ}

def drop (i : ℕ) : X →ₗ[ℝ] X where
  toFun x := x - x.val i • unit i
  map_add' x y := by
    change x+y - (x.val i + y.val i) • unit i = _
    rw [add_smul]
    abel
  map_smul' c x := by
    change c • x - (c * x.val i) • unit i = c • (x - x.val i • unit i)
    rw [smul_sub,mul_smul]

theorem drop_val (i j : ℕ) (x : X) :
    (drop i x).val j = if i = j then 0 else x.val j := by
  change x.val j - x.val i * (unit i).val j = _
  rw [unit_val]
  by_cases e : i = j <;> simp [e]

theorem drop_le (i : ℕ) (x : X) : ‖drop i x‖ ≤ ‖x‖ := by
  rw [Space.norm_le_iff]
  intro s hs
  apply le_trans _ (x.below _ hs)
  refine sum_le_sum fun j _ => ?_
  rw [drop_val]
  split <;> simp

def deletion (h : s ∉ family) : X →ₗᵢ[ℝ] (s → X) where
  toFun x i := drop i.val x
  map_add' x y := funext fun i => map_add (drop i.val) x y
  map_smul' c x := funext fun i => map_smul (drop i.val) c x
  norm_map' x := by
    change ‖(fun i : s => drop i.val x)‖ = ‖x‖
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
      exact fun i => drop_le i.val x
    apply (Space.norm_le_iff _ _).mpr
    intro t ht
    have sub : ¬ s ⊆ t := fun a => h (cover.2 _ ht _ a)
    obtain ⟨i,hi,ni⟩ := not_subset.mp sub
    have e : mass t x.val = mass t (drop i x).val := by
      apply sum_congr rfl
      intro j hj
      have ne : i ≠ j := fun e => ni (e.symm ▸ hj)
      simp [drop_val,ne]
    rw [e]
    exact ((drop i x).below t ht).trans
      (norm_le_pi_norm (fun j : s => drop j.val x) ⟨i,hi⟩)

theorem support_face {f : Y} (e : f ∈ ball.extremePoints ℝ)
    (p : ∀ i ∈ s, f (unit i) ≠ 0) : s ∈ family := by
  by_contra bad
  have z (i : s) : deletion bad (unit i.val) i = 0 := by
    change unit i.val - (unit i.val).val i.val • unit i.val = 0
    simp [unit_val]
  have t := extreme_kernel (ι := ↥s) e (deletion bad) (fun i => unit i.val) z fun i => p _ i.property
  apply bad
  intro n
  exact ⟨0,fun i hi _ => False.elim (p i hi (by rw [t]; rfl))⟩

end
end InfiniteFamilies.Coordinate.StarBoundary
