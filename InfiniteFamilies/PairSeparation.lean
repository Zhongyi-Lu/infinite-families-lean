import InfiniteFamilies.PairWeak

/-! The extreme set is uniformly separated in norm, with an explicit lower bound. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

theorem discrete_coordinate {f : Y S} (m : f ∈ extremes S.cover) (i : ℕ) :
    cf f i = -1 ∨ cf f i = 0 ∨ cf f i = 1 := by
  obtain ⟨_,_,h⟩ := extreme_signed S.independent m
  by_cases v : cf f i = 0
  · exact Or.inr (Or.inl v)
  have w := (h i).1 (by_contra fun d => v ((h i).2 d))
  rcases le_total 0 (cf f i) with p|p
  · rw [abs_of_nonneg p] at w
    exact Or.inr (Or.inr w)
  rw [abs_of_nonpos p] at w
  exact Or.inl (by linarith)

theorem parts_separated {f g : Y S} (m : f ∈ extremes S.cover) (b : g ∈ extremes S.cover)
    (v : part S i f ≠ part S i g) : 1 ≤ ‖part S i f - part S i g‖ := by
  have u := mt part_eq.mpr v
  unfold agrees at u
  push Not at u
  obtain ⟨j,d,h⟩ := u
  have l := cf_le (part S i f - part S i g) j
  change |cf (part S i f) j - cf (part S i g) j| ≤ _ at l
  rw [part_agree i f j d,part_agree i g j d] at l
  apply le_trans _ l
  rcases discrete_coordinate m j with a|a|a <;>
    rcases discrete_coordinate b j with c|c|c <;> norm_num [a,c] at h <;> norm_num [a,c]

theorem apart_layers {f : Y S} (m : f ∈ extremes S.cover) (g : Y S)
    (l : S.start ≤ j) (h : i < j) : 1 ≤ dist (peak S j f) (peak S i g) := by
  rw [dist_eq_norm]
  have w := first_bound (peak S j f - peak S i g) j
  rw [map_sub,peak_at S i g j,amplitude_after h,zero_smul,sub_zero,
    peak_norm m,amplitude_top l] at w
  exact (mul_le_mul_iff_left₀ (add_pos zero_lt_one (wp S j))).mp (by simpa using w)

theorem same_layer {f g : Y S} (m : f ∈ extremes S.cover) (b : g ∈ extremes S.cover)
    (v : peak S j f ≠ peak S j g) : 1-S.c ≤ dist (peak S j f) (peak S j g) := by
  have r := mt block_ext v
  push Not at r
  obtain ⟨i,d⟩ := r
  have l : S.start ≤ i := by
    by_contra! h
    simp [before _ h] at d
  have h : i ≤ j := by
    by_contra! w
    simp [peak_at,amplitude_after w] at d
  rw [peak_at,peak_at] at d
  have w := parts_separated m b (fun e => d (congrArg (fun y => amplitude S j i • y) e))
  have z : 1-S.c*S.c ≤ amplitude S j i := by
    rcases h.eq_or_lt with e|e
    · subst i
      rw [amplitude_top l]
      nlinarith [wp S j]
    rw [amplitude_before l e]
    linarith [mul_le_mul (wc S i) (wc S j) (wp S j).le S.pos.le]
  rw [dist_eq_norm]
  have a := (first_bound (peak S j f - peak S j g) i).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (wc S i)) (norm_nonneg _))
  rw [map_sub,peak_at,peak_at,show amplitude S j i • part S i f - amplitude S j i • part S i g =
    amplitude S j i • (part S i f - part S i g) by module,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (amp_nonneg _ _ _)] at a
  apply (mul_le_mul_iff_left₀ (add_pos zero_lt_one S.pos)).mp
  linarith [le_mul_of_one_le_right (amp_nonneg S j i) w]

theorem separated {x y : X S} (m : x ∈ atoms (X S)) (b : y ∈ atoms (X S)) (v : x ≠ y) :
    1-S.c ≤ dist x y := by
  obtain ⟨i,l,f,p,rfl⟩ := atom_iff.mp m
  obtain ⟨j,h,g,q,rfl⟩ := atom_iff.mp b
  rcases lt_trichotomy i j with u|rfl|u
  · rw [dist_comm]
    exact (sub_le_self _ S.pos.le).trans (apart_layers q f h u)
  · exact same_layer p q v
  exact (sub_le_self _ S.pos.le).trans (apart_layers p g l u)

end
end InfiniteFamilies.Coordinate.OrderedPairs
