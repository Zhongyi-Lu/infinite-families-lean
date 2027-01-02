import InfiniteFamilies.PairLayerBounds

/-! The coefficient is affine on the sphere segment. Interior weights satisfy four layer bounds. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

namespace Track

variable (D : Track S) {s : ℝ} {f : Y S}

theorem exact_point (p : 0 ≤ t) (q : t ≤ 1) : coefficient (D.point t) = t := by
  have z := D.radial_adm p q zero_le_one le_rfl
  rw [one_smul,one_mul] at z
  refine le_antisymm (coeff_le p ?_) (adm_coeff z)
  rintro s ⟨w,e,a,h⟩
  obtain ⟨n,l,f,m,rfl⟩ := atom_iff.mp a
  have h' : ‖(1:ℝ) • D.point t - s • peak S n f‖ ≤ 1-s := by rwa [one_smul]
  have o := D.first
  have y := D.second
  by_cases b : D.j < n
  · have g := D.later_bound p q zero_le_one w m b h'
    have d := mul_pos (mul_pos (wp S D.i) (wp S n)) (add_pos zero_lt_one (wp S D.j))
    refine le_trans ((mul_le_mul_iff_left₀ d).mp ?_) p
    simpa [da,db] using g
  rcases show n = D.i ∨ n = D.j by omega with b'|b'
  · subst n
    have g := D.early_bound p q zero_le_one w m h'
    exact le_trans (by simpa using g) p
  subst n
  simpa [center] using D.middle_bound p q zero_le_one w m h'

def cap (t r : ℝ) := max (max (1-r) (D.center t r)) (max (D.thirdCap r) (D.escape t r))

theorem alternatives (p : 0 ≤ t) (q : t ≤ 1) (u : 0 ≤ r)
    (m : Admits (r • D.point t) s) :
    s ≤ 1-r ∨ s ≤ D.center t r ∨ s ≤ D.thirdCap r ∨
    ∃ n, D.k < n ∧ s * (1+weight S n) ≤ D.escape t r := by
  obtain ⟨w,e,a,h⟩ := m
  obtain ⟨n,l,f,b,rfl⟩ := atom_iff.mp a
  rcases lt_or_ge D.k n with v|v
  · exact Or.inr (Or.inr (Or.inr ⟨n,v,D.escape_bound p q u w b v h⟩))
  rcases D.trich n (D.first.le.trans l) v with g|g|g
  · subst n
    exact Or.inl (D.early_bound p q u w b h)
  · subst n
    exact Or.inr (Or.inl (D.middle_bound p q u w b h))
  subst n
  exact Or.inr (Or.inr (Or.inl ((le_div_iff₀ (mul_pos (mul_pos (wp S D.i)
    (wp S D.k)) (add_pos zero_lt_one (wp S D.j)))).mpr (D.later_bound p q u w b D.jk h))))

theorem cap_upper (p : 0 ≤ t) (q : t ≤ 1) (u : 0 ≤ r) (v : r ≤ 1) :
    coefficient (r • D.point t) ≤ D.cap t r := by
  unfold cap
  refine coeff_le ((sub_nonneg.mpr v).trans ((le_max_left _ _).trans (le_max_left _ _))) ?_
  intro s m
  rcases D.alternatives p q u m with h|h|h|⟨n,_,h⟩
  · exact h.trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact h.trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact h.trans ((le_max_left _ _).trans (le_max_right _ _))
  exact (le_mul_of_one_le_right m.1 (le_add_of_nonneg_right (wp S n).le)).trans
    (h.trans ((le_max_right _ _).trans (le_max_right _ _)))

theorem escape_one (t : ℝ) : D.escape t 1 = (1-t)/2 := by
  have h := (wp S D.j).ne'
  unfold escape db
  field_simp
  ring

theorem cap_one (p : 0 ≤ t) (q : t ≤ 1) :
    D.cap t 1 = max t ((1-t)/2) := by
  have h := div_nonneg (sub_nonneg.mpr q) (show (0:ℝ) ≤ 2 by norm_num)
  simp [cap,D.escape_one,center,thirdCap,max_eq_right p,max_eq_right h]

theorem cont_center (t : ℝ) : Continuous (D.center t) := by unfold center; fun_prop
theorem cont_third : Continuous D.thirdCap := by unfold thirdCap; fun_prop
theorem cont_escape (t : ℝ) : Continuous (D.escape t) := by unfold escape; fun_prop
theorem cont_cap (t : ℝ) : Continuous (D.cap t) :=
  ((continuous_const.sub continuous_id).max (D.cont_center t)).max (D.cont_third.max (D.cont_escape t))

end Track

end
end InfiniteFamilies.Coordinate.OrderedPairs
