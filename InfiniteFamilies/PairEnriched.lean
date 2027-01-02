import InfiniteFamilies.PairExposed

/-! The same near-isometric realizations have a nonempty exposed face without extreme points. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

theorem prescribed {p : ℕ → ℝ} (S : Model) (u : ∀ i, 0 ≤ p i) (h : ∀ i, p i ≤ 1)
    (b : ∀ i < S.start, p i = 0) (e : ∀ᶠ i in atTop, p i = 0) :
    ∃ x : X S, ‖x‖ ≤ 1 ∧ ∀ i, ‖block S i x‖ = p i := by
  obtain ⟨f,m⟩ := has_extreme S
  have d : ‖f‖ ≤ 1 := by simpa [Metric.mem_closedBall] using m.1
  have l (i) : ‖p i • f‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (u i)]
    exact (mul_le_of_le_one_right (u i) d).trans (h i)
  obtain ⟨y,r,w⟩ := assemble_parts S _ l zero_le_one
  have a (i) (v : p i = 0) : part S i y = 0 := by simp [w i,v]
  have z : y ∈ carrier S := by
    refine ⟨fun i v => a i (b i v),tendsto_const_nhds.congr' ?_⟩
    filter_upwards [e] with i v
    exact (a i v).symm
  let x : X S := (⟨y,z⟩ : ↥(carrier S))
  refine ⟨x,(norm_view x).trans r,fun i => ?_⟩
  change ‖part S i y‖ = _
  rw [w,map_smul,norm_smul,component_one m,Real.norm_eq_abs,abs_of_nonneg (u i),mul_one]

theorem triple_exists (S : Model) : ∃ x : X S, ‖x‖ ≤ 1 ∧ Triple x := by
  let p := fun i => if S.start ≤ i ∧ i < S.start + 3 then (1:ℝ) else 0
  obtain ⟨x,m,h⟩ := prescribed (p := p) S (by intro i; unfold p; split <;> norm_num)
    (by intro i; unfold p; split <;> norm_num) (by intro i l; simp [p,l.not_ge])
    (by filter_upwards [eventually_ge_atTop (S.start+3)] with i l; simp [p,l.not_gt])
  refine ⟨x,m,S.start,S.start+1,S.start+2,by omega,by omega,?_,?_,?_⟩ <;>
    rw [h] <;> simp [p]

theorem enriched_spectrum (α η : ℝ) (l : 0 ≤ α) (u : α ≤ 1) (e : 0 < η) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V),
      CompleteSpace V ∧ TopologicalSpace.SeparableSpace V ∧ NearCZero V η ∧
      Polyhedral V ∧ (atoms V).Countable ∧ Profile V α ∧
      (∃ x : V, ‖x‖ ≤ 1 ∧ Misses x) ∧
      ∀ x : V, ‖x‖ ≤ 1 → (Misses x ↔ ¬ HasWeight x) := by
  obtain ⟨S,c,s,d,a,b⟩ := model_exists α η l u e
  obtain ⟨x,m,h⟩ := triple_exists S
  exact ⟨X S,inferInstance,inferInstance,c,s,d,polyhedral S,a,b,
    ⟨x,m,triple_misses m h⟩,fun _ v => misses_iff v⟩

end
end InfiniteFamilies.Coordinate.OrderedPairs
