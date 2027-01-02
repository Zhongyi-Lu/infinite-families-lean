import InfiniteFamilies.PairRadialCaps

/-! Estimates for the first three blocks after subtracting a small distant peak. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

namespace Track

variable (D : Track S) {s : ℝ} {f : Y S}

theorem head_floor (p : 0 ≤ t) (q : t ≤ 1) (l) (u : D.i ≤ l) (v : l ≤ D.k) :
    1-t ≤ ‖block S l (D.point t)‖ := by
  rw [D.norm_head p q l u v]
  exact le_add_of_nonneg_left (mul_nonneg p (amp_nonneg _ _ _))

theorem head_match (p : 0 ≤ t) (q : t ≤ 1) (l) (u : D.i ≤ l) (v : l ≤ D.k) :
    block S l (D.point t) = ‖block S l (D.point t)‖ • part S l D.f := by
  rw [D.norm_head p q l u v]
  simp only [point,tip,map_add,map_smul,peak_at,D.head l u v,smul_smul,add_smul]

theorem head_residual (p : 0 ≤ t) (q : t ≤ 1) (u : 0 ≤ r)
    (z : 1/2 ≤ r*(1-t)) (w : 0 ≤ s) (b : s ≤ 1/2)
    (a : D.k < n) (l) (g : D.i ≤ l) (e : l ≤ D.k) :
    ‖block S l (r • D.point t - s • peak S n D.f)‖ =
      r * ‖block S l (D.point t)‖ - s * (1-weight S l * weight S n) := by
  have c := e.trans_lt a
  have h : s * amplitude S n l ≤ r * ‖block S l (D.point t)‖ :=
    (mul_le_of_le_one_right w (amp_other S c.ne)).trans (b.trans
      (z.trans (mul_le_mul_of_nonneg_left (D.head_floor p q l g e) u)))
  have H : block S l (r • D.point t - s • peak S n D.f) =
      (r * ‖block S l (D.point t)‖ - s * amplitude S n l) • part S l D.f := by
    rw [map_sub,map_smul,map_smul,peak_at]
    conv_lhs => rw [D.head_match p q l g e]
    module
  rw [H,norm_smul,component_one D.ext,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h),
    mul_one,amplitude_before (D.si.trans g) c]

theorem head_small (p : 0 ≤ t) (q : t ≤ 1) (u : 0 ≤ r)
    (z : 1/2 ≤ r*(1-t)) (w : 0 ≤ s) (b : s ≤ 1/2)
    (a : D.k < n) (d : weight S n ≤ 1-r) (l) (g : D.i ≤ l) (e : l ≤ D.k) :
    ‖block S l (r • D.point t - s • peak S n D.f)‖ ≤
      r * ‖block S l (D.point t)‖ - s * r := by
  rw [D.head_residual p q u z w b a l g e]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (by
    linarith [mul_le_of_le_one_left (wp S n).le (wo S l).le]) w) _

theorem head_budget (p : 0 ≤ t) (q : t ≤ 1) (u : 0 ≤ r) (v : r ≤ 1)
    (z : 1/2 ≤ r*(1-t)) (w : 0 ≤ s) (b : s ≤ 1/2) (a : D.k < n)
    (d : s*(1+weight S n) ≤ 1/2) (y : s*(1+weight S n) ≤ D.escape t r)
    (l) (g : D.i ≤ l) (e : l ≤ D.k) :
    ‖block S l (r • D.point t - s • peak S n D.f)‖ +
      weight S l * (s * (1+weight S n)) ≤ (1-s) * (1+weight S l) := by
  rw [D.head_residual p q u z w b a l g e]
  by_cases j : l = D.j
  · subst l
    rw [D.at_j p q]
    unfold escape db at y
    unfold db
    rw [le_div_iff₀ (mul_pos zero_lt_two (wp S D.j))] at y
    linarith
  have h : ‖block S l (D.point t)‖ ≤ 1 := by
    rw [D.norm_head p q l g e]
    linarith [mul_le_of_le_one_right p (amp_other S j)]
  linarith [mul_le_of_le_one_right u h,mul_le_mul_of_nonneg_left d (wp S l).le]

theorem missing (t : ℝ) (l) (h : ¬ (D.i ≤ l ∧ l ≤ D.k)) : block S l (D.point t) = 0 := by
  rcases lt_or_ge l D.i with e|e
  · exact before _ (D.first ▸ e)
  exact D.beyond _ (lt_of_not_ge fun b => h ⟨e,b⟩)

theorem missing_norm (t r : ℝ) (w : 0 ≤ s) (n l) (h : ¬ (D.i ≤ l ∧ l ≤ D.k)) :
    ‖block S l (r • D.point t - s • peak S n D.f)‖ = s * amplitude S n l := by
  rw [map_sub,map_smul,map_smul,D.missing t l h,smul_zero,zero_sub,norm_neg,norm_smul,
    peak_norm D.ext,Real.norm_eq_abs,abs_of_nonneg w]

end Track

end
end InfiniteFamilies.Coordinate.OrderedPairs
