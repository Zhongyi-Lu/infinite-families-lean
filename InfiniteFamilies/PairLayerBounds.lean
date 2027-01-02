import InfiniteFamilies.PairTrack

/-! Quantitative obstructions for early, central, and escaping peak layers. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

namespace Track

variable (D : Track S) {s : ℝ} {f : Y S}

def center (t r : ℝ) := r*t+(1-r)*(1+D.da)/(D.da*(1+D.db))
def thirdCap (r : ℝ) := (1-r)*(1+D.da)/(D.da*D.dc*(1+D.db))
def escape (t r : ℝ) := (1+D.db-r*(1+t*D.db))/(2*D.db)

theorem radial_adm (p : 0 ≤ t) (q : t ≤ 1) (u : 0 ≤ r) (v : r ≤ 1) :
    Admits (r • D.point t) (r*t) := by
  refine ⟨mul_nonneg u p,D.tip,D.atom,?_⟩
  rw [point,smul_add,smul_smul,add_sub_cancel_left,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg u,abs_of_nonneg (sub_nonneg.mpr q)]
  have h := mul_le_of_le_one_right (sub_nonneg.mpr q) D.base
  linarith [mul_le_mul_of_nonneg_left h u]

theorem early_bound (p : 0 ≤ t) (q : t ≤ 1) (u : 0 ≤ r)
    (w : 0 ≤ s) (m : f ∈ extremes S.cover)
    (h : ‖r • D.point t - s • peak S D.i f‖ ≤ 1-s) : s ≤ 1-r := by
  have g := adm_bound w h D.jk
  rw [map_smul,map_smul,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg u,
    peak_norm m,peak_norm m,amplitude_after D.ij,amplitude_after (D.ij.trans D.jk)] at g
  apply (mul_le_mul_iff_left₀ (add_pos zero_lt_one (wp S D.j))).mp
  have e := D.tight_jk p q
  unfold tight at e
  linarith [congrArg (fun a => r*a) e]

theorem middle_bound (p : 0 ≤ t) (q : t ≤ 1) (u : 0 ≤ r)
    (w : 0 ≤ s) (m : f ∈ extremes S.cover)
    (h : ‖r • D.point t - s • peak S D.j f‖ ≤ 1-s) : s ≤ D.center t r := by
  have g := adm_bound w h (D.ij.trans D.jk)
  rw [map_smul,map_smul,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg u,
    peak_norm m,peak_norm m,amplitude_before D.si D.ij,amplitude_after D.jk,
    D.at_i p q,D.at_k p q] at g
  unfold center da db
  rw [← sub_le_iff_le_add',le_div_iff₀ (mul_pos (wp S D.i) (add_pos zero_lt_one (wp S D.j)))]
  unfold da db at g
  linarith

theorem later_bound (p : 0 ≤ t) (q : t ≤ 1) (u : 0 ≤ r)
    (w : 0 ≤ s) (m : f ∈ extremes S.cover) (l : D.j < n)
    (h : ‖r • D.point t - s • peak S n f‖ ≤ 1-s) :
    s * (D.da * weight S n * (1+D.db)) ≤ (1-r)*(1+D.da) := by
  have g := adm_bound w h D.ij
  rw [map_smul,map_smul,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg u,
    peak_norm m,peak_norm m,amplitude_before D.si (D.ij.trans l),amplitude_before D.sj l] at g
  have e := D.tight_ij p q
  unfold tight at e
  unfold da db
  linarith [congrArg (fun a => r*a) e]

theorem escape_bound (p : 0 ≤ t) (q : t ≤ 1) (u : 0 ≤ r)
    (w : 0 ≤ s) (m : f ∈ extremes S.cover) (l : D.k < n)
    (h : ‖r • D.point t - s • peak S n f‖ ≤ 1-s) :
    s*(1+weight S n) ≤ D.escape t r := by
  have g := (norm_pair _ _).mp h D.j n (D.jk.trans l)
  have e := norm_le_norm_sub_add (block S D.j (r • D.point t)) (block S D.j (s • peak S n f))
  rw [map_sub,map_sub,map_smul (block S n),map_smul (block S n),D.beyond t l,
    smul_zero,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg w,peak_norm m,
    amplitude_top (D.sk.trans l.le)] at g
  rw [map_smul, norm_smul, Real.norm_eq_abs,abs_of_nonneg u,D.at_j p q] at e
  rw [map_smul (block S D.j) s,norm_smul,Real.norm_eq_abs,abs_of_nonneg w,peak_norm m,
    amplitude_before D.sj (D.jk.trans l)] at e
  rw [map_smul,map_smul] at g
  unfold escape db
  rw [le_div_iff₀ (mul_pos zero_lt_two (wp S D.j))]
  unfold db at e
  linarith

end Track

end
end InfiniteFamilies.Coordinate.OrderedPairs
