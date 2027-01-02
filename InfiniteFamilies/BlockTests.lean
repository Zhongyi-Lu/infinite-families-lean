import InfiniteFamilies.HullRadius

/-! Testing a norm bound on every finite block. -/
namespace InfiniteFamilies.Coordinate.Sections
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure
variable {F : Set (Finset ℕ)} {hf : FullCover F} {P : Partition} {s : Finset ℕ}
variable {f g h : Dual.Star hf} {i j n k : ℕ} {r α c : ℝ}

variable {M β : ℝ}

def Bad (f : Dual.Star hf) (s : Finset ℕ) (n : ℕ) (M β : ℝ) :=
  ∀ g ∈ stage hf n, ∀ h : Dual.Star hf, agrees s h (M • f - g) → M-β ≤ ‖h‖

theorem norm_from_blocks (p : Independent F P) (d : 0 < r)
    (l : ∀ j, ∃ h : Dual.Star hf, ‖h‖ ≤ r ∧ agrees (P.D j) f h) : ‖f‖ ≤ r := by
  have a : ‖r⁻¹ • f‖ ≤ 1 := by
    apply op_le zero_le_one
    apply p.paste
    intro j x
    obtain ⟨g,h,e⟩ := l j
    have b : ‖r⁻¹ • g‖ ≤ 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos d,inv_mul_le_iff₀ d,mul_one]
      exact h
    obtain ⟨s,v,m,t⟩ := local_test _ b (P.D j) x
    refine ⟨s,v,m,le_trans (le_of_eq (sum_congr rfl fun i hi => ?_)) t⟩
    change |x i| * |r⁻¹ * cf f i| = |x i| * |r⁻¹ * cf g i|
    rw [e i hi]
  rwa [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos d,inv_mul_le_iff₀ d,mul_one] at a

end
end InfiniteFamilies.Coordinate.Sections
