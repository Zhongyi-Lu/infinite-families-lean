import InfiniteFamilies.FaceAverages
import Mathlib.Analysis.Convex.Extreme

/-! Precision and cardinality bounds for finite blocks. -/
namespace InfiniteFamilies.Coordinate.Boundary
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {F : Set (Finset ℕ)} {hf : FullCover F} {s t : Finset ℕ} {i j n : ℕ}

variable {q k : ℕ}

theorem precision (k : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∃ q : ℕ, 0 < q ∧ (k:ℝ) * (q:ℝ)⁻¹ < ε := by
  obtain ⟨q,h⟩ := exists_nat_gt ((k:ℝ)/ε)
  have z : (0:ℝ) < q := lt_of_le_of_lt (by positivity) h
  exact ⟨q,by exact_mod_cast z,by
    rw [← div_eq_mul_inv,div_lt_iff₀ z,mul_comm]
    exact (div_lt_iff₀ p).mp h⟩

theorem card_bound (f : Dual.Star hf) (b : ‖f‖ ≤ 1) (s : Finset ℕ) (r : ℕ)
    (h : ∀ t ⊆ s, t ∈ F → t.card ≤ r) :
    ∑ i ∈ s, |cf f i| ≤ (r:ℝ) := by
  let x := vec hf s (fun _ => 1)
  have cap : ‖x‖ ≤ (r:ℝ) := by
    rw [Space.norm_le_iff]
    intro t ht
    have d := h (t ∩ s) inter_subset_right (hf.2 _ ht _ inter_subset_left)
    have e : mass t x.val = ((t ∩ s).card : ℝ) := by
      unfold x mass
      simp only [vec_val,apply_ite abs,abs_one,abs_zero,← sum_filter,
        filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one]
    rw [e]
    exact_mod_cast d
  have g := (control f x s).trans
    ((mul_le_mul_of_nonneg_right b (norm_nonneg _)).trans (by simpa using cap : 1 * ‖x‖ ≤ (r:ℝ)))
  refine le_trans (le_of_eq (sum_congr rfl fun i hi => ?_)) g
  simp [x,vec_val,hi]

end
end InfiniteFamilies.Coordinate.Boundary
