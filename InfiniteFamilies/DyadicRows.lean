import InfiniteFamilies.FaceDetection
import InfiniteFamilies.NaturalDensity

/-! Ordinary density zero and a single additive summability condition
as the exhaustion of one pointwise bounded family of positive charges. -/

namespace InfiniteFamilies.Coordinate
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Crossing
open Density
variable {F : Set (Finset ℕ)} {w : ℕ → ℝ} {A : Set ℕ}

def blockRow (j x : ℕ) : ℝ := if x ∈ dyadic j then (2^j : ℝ)⁻¹ else 0

def system (w : ℕ → ℝ) := insert w (Set.range blockRow)

def intersection (w : ℕ → ℝ) : Set (Set ℕ) :=
  {A | ZeroDensity A ∧ ExhRows {w} A}

theorem block_mass (s : Finset ℕ) (j : ℕ) :
    mass s (blockRow j) = ((s ∩ dyadic j).card : ℝ) / 2^j := by
  rw [show blockRow j = (fun x => if x ∈ dyadic j then (2^j : ℝ)⁻¹ else 0) from rfl,
    masked_mass s (dyadic j) (fun _ => (2^j : ℝ)⁻¹),mass,sum_const,nsmul_eq_mul,
    abs_of_pos (by positivity),div_eq_mul_inv]

theorem system_pt (w : ℕ → ℝ) : PointFinite (system w) := by
  intro x
  refine ⟨max |w x| 1,?_⟩
  rintro _ (rfl | ⟨j,rfl⟩)
  · exact le_max_left _ _
  apply le_trans _ (le_max_right _ _)
  unfold blockRow
  split
  · rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  simp

theorem large_index {j x : ℕ} (hx : x ∈ dyadic j) : j < x :=
  Nat.lt_two_pow_self.trans_le (mem_Ico.mp hx).1

theorem block_exh : ExhRows (Set.range blockRow) A ↔ ZeroDensity A := by
  constructor
  · intro h
    apply Density.small_zero
    intro ε pe
    obtain ⟨N,le⟩ := h ε pe
    refine ⟨N,?_⟩
    rintro n hn u hu
    have sub : (dyadic n).filter (· ∈ A) ⊆ dyadic n := filter_subset _ _
    have b := le _ (fun _ hi => (mem_filter.mp hi).2)
      (fun _ hi => hn.trans (large_index (sub hi)).le) _ ⟨n,rfl⟩
    rw [block_mass,inter_eq_left.mpr sub] at b
    rw [show u = (fun _ => (2^n : ℝ)⁻¹) from Set.mem_singleton_iff.mp hu,
      mass,sum_const,nsmul_eq_mul,abs_of_pos (by positivity),← div_eq_mul_inv]
    exact b
  · intro h ε pe
    obtain ⟨N,le⟩ := zero_small h ε pe
    refine ⟨2^N,?_⟩
    rintro s sub late _ ⟨j,rfl⟩
    change mass s (fun x => if x ∈ dyadic j then (2^j : ℝ)⁻¹ else 0) ≤ ε
    rw [masked_mass s (dyadic j) (fun _ => (2^j : ℝ)⁻¹)]
    by_cases hj : N ≤ j
    · apply le_trans _ (le j hj _ (Set.mem_singleton _))
      apply mass_mono
      intro i hi
      exact mem_filter.mpr ⟨(mem_inter.mp hi).2,sub (mem_inter.mp hi).1⟩
    have e : Disjoint s (dyadic j) := disjoint_left.mpr fun i hi b =>
      (mem_Ico.mp b).2.not_ge ((Nat.pow_le_pow_right (by decide : 2 > 0)
        (show j+1 ≤ N by omega)).trans (late i hi))
    rw [disjoint_iff_inter_eq_empty.mp e]
    simpa [mass] using pe.le

theorem system_iff (w : ℕ → ℝ) (A : Set ℕ) : ExhRows (system w) A ↔ A ∈ intersection w := by
  change _ ↔ ZeroDensity A ∧ ExhRows {w} A
  rw [← block_exh]
  constructor
  · intro h
    constructor
    · intro ε pe
      obtain ⟨N,b⟩ := h ε pe
      exact ⟨N,fun s sub late u hu => b s sub late u (Or.inr hu)⟩
    · intro ε pe
      obtain ⟨N,b⟩ := h ε pe
      exact ⟨N,fun s sub late u hu => b s sub late u (Or.inl (Set.mem_singleton_iff.mp hu))⟩
  · rintro ⟨z,e⟩ ε pe
    obtain ⟨N,a⟩ := z ε pe
    obtain ⟨M,b⟩ := e ε pe
    refine ⟨max N M,?_⟩
    rintro s sub late u (rfl | h)
    · exact b s sub (fun i hi => (le_max_right _ _).trans (late i hi)) _ (Set.mem_singleton _)
    exact a s sub (fun i hi => (le_max_left _ _).trans (late i hi)) u h

theorem nonpathological (w : ℕ → ℝ) : NonpathologicalP (intersection w) :=
  (nonpathologicalP_iff _).mpr ⟨_,system_pt w,fun A => (system_iff w A).symm⟩

end Crossing
end
end InfiniteFamilies.Coordinate
