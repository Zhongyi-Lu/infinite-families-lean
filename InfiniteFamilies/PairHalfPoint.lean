import InfiniteFamilies.PairSparse

/-! An arbitrarily small point with a spare coordinate in each active block. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

structure Thin (S : Model) (x : X S) where
  f : Y S
  ext : f ∈ extremes S.cover
  nonzero : ∀ j, S.start < j → 0 < ‖block S j x‖
  against : ∀ n, ∀ g ∈ extremes S.cover, ∀ b : ℝ, 0 ≤ b →
    b ≤ ‖block S n x - b • part S n g‖
  along : ∀ n, ∀ b : ℝ, (1-S.c)/4 ≤ b → ‖block S n x - b • part S n f‖ ≤ b

theorem thin_exists (u : Spare S) (p : 0 < ε) :
    ∃ x : X S, ‖x‖ < ε ∧ Nonempty (Thin S x) := by
  obtain ⟨f,m⟩ := has_extreme S
  choose k d v using chosen_coordinate m
  let h := min (ε/2) ((1-S.c)/4)
  have l : 0 < h := lt_min (half_pos p) (by linarith [S.small])
  let a (i) := if S.start < i then h * weight S i else 0
  have b (i) : 0 ≤ a i := by unfold a; split; exact (mul_pos l (wp S i)).le; exact le_rfl
  have c (i) : a i ≤ h := by
    unfold a
    split
    · exact mul_le_of_le_one_right l.le (wo S i).le
    exact l.le
  have z : Tendsto a atTop (𝓝 0) := by
    have w : Tendsto (fun i => h * weight S i) atTop (𝓝 0) := by
      simpa only [mul_zero] using (weight_zero S).const_mul h
    exact w.congr' ((eventually_gt_atTop S.start).mono (fun i r => by simp [a,r]))
  let g (i) := a i • single S (k i) f
  have G (i) : ‖g i‖ = a i := by
    unfold g
    rw [norm_smul,single_norm m (v i),Real.norm_eq_abs,
      abs_of_nonneg (b i),mul_one]
  obtain ⟨y,w,r⟩ := assemble_parts S g (fun i => (G i).trans_le (c i)) l.le
  have Y (i) : part S i y = g i := by rw [r]; simp only [g,map_smul,part_single f (d i)]
  have M : y ∈ carrier S := by
    refine ⟨fun i t => ?_,tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
    · simp [Y i,g,a,t.not_gt]
    simp only [Y,G]
    exact z
  let x : X S := (⟨y,M⟩ : ↥(carrier S))
  have B (i) : block S i x = g i := Y i
  refine ⟨x,lt_of_le_of_lt ((norm_view x).trans w) ((min_le_left _ _).trans_lt (half_lt_self p)),
    ⟨⟨f,m,?_,?_,?_⟩⟩⟩
  · intro i t
    rw [B,G]
    simpa only [a,ite_eq_left t] using mul_pos l (wp S i)
  · intro i F H s P
    rw [B]
    by_cases t : S.start < i
    · exact sparse_lower u (Nat.zero_le _ |>.trans_lt t) (d i) H f (a i) P
    simp [g,a,t,norm_smul,component_one H,Real.norm_eq_abs,abs_of_nonneg P]
  intro i s t
  rw [B]
  exact sparse_upper m (d i) (b i) ((c i).trans ((min_le_right _ _).trans t))

end
end InfiniteFamilies.Coordinate.OrderedPairs
