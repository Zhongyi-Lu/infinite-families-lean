import InfiniteFamilies.PairSeriesGap

/-! The Aron–Lohman coefficient, extended by zero when no positive weight exists. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : V}

def Admits (x : V) (s : ℝ) : Prop :=
  0 ≤ s ∧ ∃ e ∈ atoms V, ‖x - s • e‖ ≤ 1-s

def coefficient (x : V) := sSup (insert 0 {s | Admits x s})

theorem adm_le {s : ℝ} (m : Admits x s) : s ≤ 1 := by
  obtain ⟨_,_,_,h⟩ := m
  exact sub_nonneg.mp ((norm_nonneg _).trans h)

theorem coeff_le (p : 0 ≤ a) (h : ∀ s, Admits x s → s ≤ a) : coefficient x ≤ a :=
  csSup_le ⟨0,Set.mem_insert _ _⟩ (by
    rintro y (rfl|l)
    · exact p
    · exact h y l)

theorem adm_coeff (m : Admits x a) : a ≤ coefficient x := by
  apply le_csSup _ (Set.mem_insert_of_mem _ (show a ∈ {s | Admits x s} from m))
  refine ⟨1,?_⟩
  rintro y (rfl|l)
  · exact zero_le_one
  · exact adm_le l

theorem adm_bound {x e : X S} (p : 0 ≤ a) (h : ‖x - a • e‖ ≤ 1-a) (l : i < j) :
    ‖block S i x‖ + weight S i * ‖block S j x‖ ≤
      (1-a)*(1+weight S i) + a*(‖block S i e‖ + weight S i * ‖block S j e‖) := by
  have q (k) : ‖block S k x‖ ≤ ‖block S k (x-a • e)‖ + a * ‖block S k e‖ := by
    rw [map_sub,map_smul,← show ‖a • block S k e‖ = a * ‖block S k e‖ by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg p]]
    exact norm_le_norm_sub_add _ _
  linarith [(norm_pair _ _).mp h i j l,q i,mul_le_mul_of_nonneg_left (q j) (wp S i).le]

theorem peak_norm {f : Y S} (h : f ∈ extremes S.cover) (k i : ℕ) :
    ‖block S i (peak S k f)‖ = amplitude S k i := by
  rw [peak_at,norm_smul,component_one h,Real.norm_eq_abs,abs_of_nonneg (amp_nonneg _ _ _),mul_one]

end
end InfiniteFamilies.Coordinate.OrderedPairs
