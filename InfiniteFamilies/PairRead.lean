import InfiniteFamilies.PairLower

/-! Read one normalized block of a dyadic average using signed averages of a controlled depth. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

def readAt (S : Model) (i : ℕ) : X S →ₗ[ℝ] Y S :=
  (1 + weight S i)⁻¹ • block S i

theorem read_le (x : X S) (i : ℕ) : ‖readAt S i x‖ ≤ ‖x‖ := by
  have h := add_pos zero_lt_one (wp S i)
  rw [readAt,LinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos h,
    inv_mul_le_iff₀ h,mul_comm]
  exact first_bound x i

theorem read_peak (l : S.start ≤ i) (f : Y S) : readAt S i (peak S i f) = part S i f := by
  rw [readAt,LinearMap.smul_apply,peak_at,amplitude_top l,
    inv_smul_smul₀ (add_pos zero_lt_one (wp S i)).ne']

theorem sign_stage {f : Y S} (m : f ∈ extremes S.cover) (h : t ∈ averages signs n) :
    t • f ∈ stage S.cover n := by
  induction n generalizing t with
  | zero =>
    have a : |t| = 1 := h
    rcases le_total 0 t with l|l
    · rw [abs_of_nonneg l] at a
      rw [a,one_smul]
      exact extreme_signed S.independent m
    rw [abs_of_nonpos l] at a
    rw [show t = -1 by linarith,show (-1:ℝ) • f = -f by module]
    exact extreme_signed S.independent (atom_neg m)
  | succ n ih =>
    rw [averages] at h
    obtain ⟨u,d,v,b,rfl⟩ := h
    rw [stage]
    exact ⟨_,ih d,_,ih b,by unfold halfSum; module⟩

theorem read_atom (i : ℕ) {x : X S} (m : x ∈ atoms (X S))
    (u : ∀ t : ℝ, |t| ≤ 1 → ∃ r ∈ averages signs k, |t-r| < ε) :
    ∃ f ∈ stage S.cover k, ‖readAt S i x - part S i f‖ < ε := by
  obtain ⟨j,l,g,d,rfl⟩ := atom_iff.mp m
  let t := amplitude S j i / (1 + weight S i)
  have b : amplitude S j i ≤ 1 + weight S i := by
    by_cases h : i = j
    · subst i; rw [amplitude_top l]
    exact (amp_other S h).trans (le_add_of_nonneg_right (wp S i).le)
  have a := add_pos zero_lt_one (wp S i)
  obtain ⟨r,h,v⟩ := u t (by
    rw [abs_of_nonneg (div_nonneg (amp_nonneg S j i) a.le)]
    exact (div_le_one a).mpr b)
  refine ⟨_,sign_stage d h,?_⟩
  rw [readAt,LinearMap.smul_apply,peak_at,map_smul,smul_smul,
    show (1+weight S i)⁻¹ * amplitude S j i = t by unfold t; rw [div_eq_inv_mul],
    show t • part S i g - r • part S i g = (t-r) • part S i g by module,
    norm_smul,Real.norm_eq_abs,component_one d,mul_one]
  exact v

theorem read_average (i : ℕ) {x : X S} (m : x ∈ averages (atoms (X S)) n)
    (u : ∀ t : ℝ, |t| ≤ 1 → ∃ r ∈ averages signs k, |t-r| < ε) :
    ∃ f ∈ stage S.cover (k+n), ‖readAt S i x - part S i f‖ < ε := by
  induction n generalizing x with
  | zero => exact read_atom i m u
  | succ n ih =>
    rw [averages] at m
    obtain ⟨y,a,z,b,rfl⟩ := m
    obtain ⟨f,h,l⟩ := ih a
    obtain ⟨g,d,e⟩ := ih b
    refine ⟨halfSum f g,by rw [← Nat.add_assoc,stage]; exact ⟨_,h,_,d,rfl⟩,?_⟩
    unfold halfSum
    rw [map_add,map_smul,map_smul,map_add,map_smul,map_smul]
    have j := blend_error (t := 1/2) (by norm_num) (by norm_num) l e
    rwa [show (1:ℝ)-1/2 = 1/2 by norm_num] at j

end
end InfiniteFamilies.Coordinate.OrderedPairs
