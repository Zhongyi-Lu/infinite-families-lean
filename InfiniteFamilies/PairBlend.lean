import InfiniteFamilies.PairFaces

/-! Every point is a convex combination of a single peak and a point of the original ball. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

def blend (S : Model) (j : ℕ) (t : ℝ) (i : ℕ) :=
  t * amplitude S j i + (1-t)

theorem peak_profile {x : X S} (m : ‖x‖ ≤ 1) (l : 1 < ‖block S j x‖) :
    S.start ≤ j ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ i, ‖block S i x‖ ≤ blend S j t i := by
  have live : S.start ≤ j := by
    by_contra! h
    rw [before x h,norm_zero] at l
    linarith
  let t := (‖block S j x‖ - 1) / weight S j
  have pos : 0 < t := div_pos (sub_pos.mpr l) (wp S j)
  have b : t ≤ 1 := (div_le_one (wp S j)).mpr (by linarith [unit_bound m j])
  have d : ‖block S j x‖ = 1 + t * weight S j := by
    unfold t
    rw [div_mul_cancel₀ _ (wp S j).ne']
    ring
  refine ⟨live,t,pos,b,fun i => ?_⟩
  unfold blend
  by_cases u : i < S.start
  · rw [before x u,norm_zero]
    exact add_nonneg (mul_nonneg pos.le (amp_nonneg _ _ _)) (sub_nonneg.mpr b)
  rcases lt_trichotomy i j with h|h|h
  · rw [amplitude_before (not_lt.mp u) h]
    have y := pair_bound m h
    rw [d] at y
    linarith
  · subst i
    rw [amplitude_top live,d]
    exact le_of_eq (by ring)
  rw [amplitude_after h]
  have y := pair_bound m h
  rw [d] at y
  exact le_of_mul_le_mul_left (by linarith) (wp S j)

theorem normalize_parts (x : X S) (d : ℕ → ℝ) (m : ∀ i, ‖block S i x‖ ≤ d i) :
    ∃ f : Y S, ‖f‖ ≤ 1 ∧ ∀ i, block S i x = d i • part S i f := by
  let y (i : ℕ) := (d i)⁻¹ • block S i x
  have b (i) : ‖y i‖ ≤ 1 := by
    have u := (norm_nonneg _).trans (m i)
    rcases u.eq_or_lt with e|e
    · simp [y,← e]
    unfold y
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos e,inv_mul_le_iff₀ e,mul_one]
    exact m i
  obtain ⟨f,h,v⟩ := assemble_parts S y b zero_le_one
  refine ⟨f,h,fun i => ?_⟩
  have c : part S i (block S i x) = block S i x := by
    change part S i (part S i (view S x)) = _
    rw [part_part,ite_eq_left rfl]; rfl
  rw [v]
  unfold y
  rw [map_smul,c]
  by_cases u : d i = 0
  · simp [u,norm_le_zero_iff.mp ((m i).trans_eq u)]
  rw [smul_inv_smul₀ u]

theorem blend_split {x : X S}
    (h : ∀ i, ‖block S i x‖ ≤ blend S j t i) :
    ∃ (f : Y S) (z : X S), ‖f‖ ≤ 1 ∧ ‖view S z‖ ≤ 1 ∧
      t • peak S j f + (1-t) • z = x := by
  obtain ⟨f,b,m⟩ := normalize_parts x _ h
  by_cases u : t = 1
  · subst t
    refine ⟨f,0,b,by simp,?_⟩
    simp only [sub_self,zero_smul,one_smul,add_zero]
    apply block_ext
    intro i
    rw [peak_at,m]
    simp [blend]
  let z := (1-t)⁻¹ • (x - t • peak S j f)
  have a : 1-t ≠ 0 := sub_ne_zero.mpr (Ne.symm u)
  have k (i) : part S i (view S z) = part S i f := by
    change block S i z = _
    unfold z
    rw [map_smul,map_sub,map_smul,peak_at,m,inv_smul_eq_iff₀ a]
    unfold blend
    module
  refine ⟨f,z,b,by rw [part_ext k]; exact b,?_⟩
  unfold z
  rw [smul_inv_smul₀ a]
  abel

theorem single_split {x : X S} (m : ‖x‖ ≤ 1) :
    ∃ j ≥ S.start, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    ∃ (f : Y S) (z : X S), ‖f‖ ≤ 1 ∧ ‖view S z‖ ≤ 1 ∧
      t • peak S j f + (1-t) • z = x := by
  by_cases h : ∀ i, ‖block S i x‖ ≤ 1
  · exact ⟨S.start,le_rfl,0,le_rfl,zero_le_one,0,x,by simp,of_parts zero_le_one h,by simp⟩
  push Not at h
  obtain ⟨j,l⟩ := h
  obtain ⟨u,t,p,q,v⟩ := peak_profile m l
  exact ⟨j,u,t,p.le,q,blend_split v⟩

end
end InfiniteFamilies.Coordinate.OrderedPairs
