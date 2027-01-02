import InfiniteFamilies.PairSupporting

/-! A single norm-attaining functional detects the obstruction at any given point. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

theorem triple_misses {x : X S} (m : ‖x‖ ≤ 1) (d : Triple x) : Misses x := by
  obtain ⟨i,j,k,l,v,u,h,g⟩ := d
  obtain ⟨F,p,a,f⟩ := pair_support l (tight_unit u h)
  obtain ⟨G,q,b,r⟩ := pair_support (l.trans v) (tight_unit u g)
  obtain ⟨H,s,c,t⟩ := pair_support v (tight_unit h g)
  let L := (1/3:ℝ) • (F + G + H)
  have eq (y) : L y = (1/3:ℝ) * (F y + G y + H y) := rfl
  have e : L x = 1 := by rw [eq,a,b,c]; norm_num
  have bound : ‖L‖ ≤ 1 := by
    unfold L
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/3)]
    linarith [norm_add_le F G,norm_add_le (F+G) H]
  refine ⟨L,le_antisymm bound ?_,e,?_⟩
  · have w := (L.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg L) m)
    simpa only [e,norm_one] using w
  intro y z
  have w : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall] using z.1
  have A := (upper_eval p y).trans w
  have B := (upper_eval q y).trans w
  have C := (upper_eval s y).trans w
  rw [eq]
  by_contra! R
  exact no_three z l v (f y w (by linarith)) (r y w (by linarith)) (t y w (by linarith))

theorem misses_iff {x : X S} (m : ‖x‖ ≤ 1) : Misses x ↔ ¬ HasWeight x := by
  refine ⟨fun h d => not_misses d h,fun h => triple_misses m ?_⟩
  exact of_not_not (fun z => h ((hasWeight_iff m).mpr z))

end
end InfiniteFamilies.Coordinate.OrderedPairs
