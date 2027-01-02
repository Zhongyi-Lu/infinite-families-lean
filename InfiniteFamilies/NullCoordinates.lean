import InfiniteFamilies.SequenceProfile

/-! Real null sequences with the supremum norm and their dense finite truncations. -/
namespace InfiniteFamilies.Coordinate.SequenceHull
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections
variable {F : Set (Finset ℕ)} {hf : FullCover F} {P : Partition} {s : Finset ℕ}
variable {f g h : Dual.Star hf} {i j n k : ℕ} {r α c : ℝ}
variable {ε : ℝ}
variable {e : Dual.Star hf} {x y : Sequences}

def eventuallyZero : Submodule ℝ Sequences where
  carrier := {x | ∀ᶠ n in atTop, x n = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro x y h k
    change ∀ᶠ n in atTop, x n = 0 at h
    change ∀ᶠ n in atTop, y n = 0 at k
    change ∀ᶠ n in atTop, x n + y n = 0
    filter_upwards [h,k] with n a b
    rw [a,b,add_zero]
  smul_mem' := by
    intro a x h
    change ∀ᶠ n in atTop, x n = 0 at h
    change ∀ᶠ n in atTop, a * x n = 0
    filter_upwards [h] with n e
    rw [e,mul_zero]

def nulls := eventuallyZero.topologicalClosure

theorem nulls_complete : CompleteSpace nulls :=
  eventuallyZero.isClosed_topologicalClosure.completeSpace_coe

theorem mem_nulls : x ∈ nulls ↔ Tendsto (fun i => x i) atTop (𝓝 0) := by
  constructor
  · intro h
    apply Metric.tendsto_nhds.mpr
    intro ε d
    obtain ⟨y,k,l⟩ := Metric.mem_closure_iff.mp h _ d
    rw [dist_eq_norm] at l
    change ∀ᶠ n in atTop, y n = 0 at k
    filter_upwards [k] with n e
    rw [Real.dist_eq,← e]
    exact (seq_le (x-y) n).trans_lt l
  intro h
  apply Metric.mem_closure_iff.mpr
  intro ε d
  obtain ⟨k,b⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp h _ (half_pos d))
  let y : Sequences := pack (fun i => if i < k then x i else 0) (α := ‖x‖) (by
    intro i
    split
    · exact seq_le x i
    simp)
  have a : y ∈ eventuallyZero := by
    change ∀ᶠ n in atTop, (if n < k then x n else 0) = 0
    filter_upwards [eventually_ge_atTop k] with n m
    exact ite_eq_right (not_lt_of_ge m)
  refine ⟨y,a,?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self d)
  apply lp.norm_le_of_forall_le (half_pos d).le
  intro i
  change ‖x i - (if i < k then x i else 0)‖ ≤ ε/2
  by_cases t : i < k
  · simpa [t] using (half_pos d).le
  simpa [t,dist_eq_norm] using (b i (le_of_not_gt t)).le

end
end InfiniteFamilies.Coordinate.SequenceHull
