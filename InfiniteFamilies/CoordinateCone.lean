import InfiniteFamilies.BoundedScalars

/-! Disjoint open convex sets for separating one sequence coordinate at a time. -/
namespace InfiniteFamilies.Coordinate.Sections
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {T : Sequences →ₗᵢ[ℝ] X} {H : Set X} {α : ℝ} {i : ℕ}


def above (T : Sequences →ₗᵢ[ℝ] X) (α : ℝ) (i : ℕ) :=
  {x | ∃ a : Sequences, ‖T a - x‖ + α < a i}

theorem above_open : IsOpen (above T α i) := by
  have e : above T α i = ⋃ a : Sequences, {x | ‖T a - x‖ + α < a i} := by
    ext x
    simp [above]
  rw [e]
  exact isOpen_iUnion fun _ => isOpen_lt
    ((continuous_const.sub continuous_id).norm.add continuous_const) continuous_const

theorem above_convex : Convex ℝ (above T α i) := by
  rintro x ⟨a,p⟩ y ⟨b,q⟩ r s hr hs e
  refine ⟨r • a + s • b,?_⟩
  have u := norm_add_le (r • (T a - x)) (s • (T b - y))
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hr,abs_of_nonneg hs] at u
  have t : r*(‖T a - x‖+α) + s*(‖T b - y‖+α) < r*a i + s*b i := by
    rcases hr.eq_or_lt with h|h
    · subst r
      simpa [show s = 1 by linarith] using q
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left p h) (mul_le_mul_of_nonneg_left q.le hs)
  rw [map_add,map_smul,map_smul,
    show r • T a + s • T b - (r • x + s • y) = r • (T a-x) + s • (T b-y) by module]
  change _ < r * a i + s * b i
  linarith [congrArg (fun z : ℝ => z * α) e]

def ones : Sequences :=
  ⟨fun _ => 1,memℓp_infty_iff.mpr ⟨1,by rintro _ ⟨j,rfl⟩; simp⟩⟩

theorem above_separate (c : Convex ℝ H)
    (m : ∀ a : Sequences, ∀ h ∈ H, ‖a‖ - α ≤ ‖T a - h‖) (i : ℕ) :
    ∃ L : X →L[ℝ] ℝ, ∀ h ∈ H, ∀ a : Sequences, ∀ x : X,
      ‖x‖ + α < a i → L h < L (T a - x) := by
  have d : Disjoint (above T α i) H := by
    apply Set.disjoint_left.mpr
    rintro x ⟨a,h⟩ b
    linarith [m a x b,(le_abs_self _).trans (seq_le a i)]
  obtain ⟨f,u,b,e⟩ := geometric_hahn_banach_open above_convex above_open c d
  refine ⟨-f,fun h z a x r => ?_⟩
  have l : T a - x ∈ above T α i := ⟨a,by rwa [sub_sub_cancel]⟩
  exact neg_lt_neg ((b _ l).trans_le (e h z))

end
end InfiniteFamilies.Coordinate.Sections
