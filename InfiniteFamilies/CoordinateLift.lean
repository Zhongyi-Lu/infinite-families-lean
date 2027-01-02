import InfiniteFamilies.CoordinateCone

/-! Contractive extensions of the coordinate functionals with a second bound on the convex set. -/
namespace InfiniteFamilies.Coordinate.Sections
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {T : Sequences →ₗᵢ[ℝ] X} {H : Set X} {α : ℝ} {i : ℕ}


theorem coordinate_lift (c : Convex ℝ H) (z : (0:X) ∈ H) (p : 0 ≤ α)
    (s : ∀ h ∈ H, -h ∈ H)
    (m : ∀ a : Sequences, ∀ h ∈ H, ‖a‖ - α ≤ ‖T a - h‖) (i : ℕ) :
    ∃ L : X →L[ℝ] ℝ, (∀ a, L (T a) = a i) ∧ (∀ x, |L x| ≤ ‖x‖) ∧
      ∀ h ∈ H, |L h| ≤ α := by
  obtain ⟨f,d⟩ := above_separate c m i
  have pos : 0 < f (T ones) := by
    have w := d 0 z ((α+1) • ones) 0 (by
      change ‖(0:X)‖ + α < (α+1)*1
      simp)
    rw [map_zero,sub_zero,map_smul,map_smul,smul_eq_mul] at w
    exact pos_of_mul_pos_right w (by linarith)
  let L := (f (T ones))⁻¹ • f
  have e : L (T ones) = 1 := inv_mul_cancel₀ pos.ne'
  have sep (h) (b : h ∈ H) (a : Sequences) (x : X) (t : ‖x‖+α < a i) :
      L h < L (T a - x) := mul_lt_mul_of_pos_left (d h b a x t) (inv_pos.mpr pos)
  have strict (a : Sequences) (x : X) (t : ‖x‖ < a i) : 0 < L (T a - x) := by
    let r := (α+1)/(a i-‖x‖)
    have rpos : 0 < r := div_pos (by linarith) (sub_pos.mpr t)
    have v := sep 0 z (r • a) (r • x) (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos rpos]
      change r * ‖x‖ + α < r * a i
      have w : r*(a i-‖x‖) = α+1 := div_mul_cancel₀ _ (sub_pos.mpr t).ne'
      linarith)
    rw [map_zero,map_smul,← smul_sub r (T a) x,map_smul,smul_eq_mul] at v
    exact pos_of_mul_pos_right v rpos.le
  have low (a : Sequences) (x : X) : a i - ‖x‖ ≤ L (T a - x) := by
    by_contra! h
    let k := L (T a - x)
    have u := strict (a - k • ones) x (by
      change ‖x‖ < a i - k * 1
      unfold k
      linarith)
    simp only [map_sub,map_smul,smul_eq_mul,e] at u
    unfold k at u
    rw [map_sub] at u
    linarith
  have eq (a : Sequences) : a i ≤ L (T a) := by simpa using low a 0
  have up (x : X) : L x ≤ ‖x‖ := by
    have h := low 0 x
    rw [map_zero,zero_sub,map_neg] at h
    change 0 - ‖x‖ ≤ -L x at h
    linarith
  have cap (x) (b : x ∈ H) : L x ≤ α := by
    by_contra! h
    have u := sep x b (L x • ones) 0 (by
      change ‖(0:X)‖ + α < L x * 1
      simpa using h)
    rw [sub_zero,map_smul,map_smul,smul_eq_mul,e,mul_one] at u
    exact lt_irrefl _ u
  refine ⟨L,fun a => le_antisymm ?_ (eq a),fun x => abs_le.mpr ⟨?_,up x⟩,
    fun h b => abs_le.mpr ⟨?_,cap h b⟩⟩
  · have l := eq (-a)
    rw [map_neg,map_neg] at l
    exact neg_le_neg_iff.mp l
  · have l := up (-x)
    rw [map_neg,norm_neg] at l
    exact neg_le.mp l
  have l := cap (-h) (s h b)
  rw [map_neg] at l
  exact neg_le.mp l

end
end InfiniteFamilies.Coordinate.Sections
