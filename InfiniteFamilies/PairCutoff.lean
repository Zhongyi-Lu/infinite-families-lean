import InfiniteFamilies.PairTypeV

/-! Approximate extreme coefficients by restricting the allowed norming gaps. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x y e : V} {s : ℝ}

def Eligible (T : Set (V →ₗ[ℝ] ℝ)) (n : ℕ) (e : V) :=
  ∀ g ∈ T, g e < 1 → 1 ≤ (n:ℝ) * (1-g e)

def Restricted (T : Set (V →ₗ[ℝ] ℝ)) (n : ℕ) (x : V) (s : ℝ) :=
  0 ≤ s ∧ ∃ e ∈ atoms V, Eligible T n e ∧ ‖x-s • e‖ ≤ 1-s

def cutoff (T : Set (V →ₗ[ℝ] ℝ)) (n : ℕ) (x : V) :=
  sSup (insert 0 {s | Restricted T n x s})

variable {T : Set (V →ₗ[ℝ] ℝ)}

theorem restricted_adm (h : Restricted T n x a) : Admits x a := by
  obtain ⟨p,e,w,_,b⟩ := h
  exact ⟨p,e,w,b⟩

theorem below_cutoff (h : a = 0 ∨ Restricted T n x a) : a ≤ cutoff T n x := by
  apply le_csSup _ (show a ∈ insert 0 {s | Restricted T n x s} from h)
  refine ⟨1,?_⟩
  rintro y (rfl|l)
  · exact zero_le_one
  · exact adm_le (restricted_adm l)

theorem cutoff_le (p : 0 ≤ a) (h : ∀ s, Restricted T n x s → s ≤ a) : cutoff T n x ≤ a :=
  csSup_le ⟨0,Set.mem_insert _ _⟩ (by
    rintro y (rfl|l)
    · exact p
    · exact h y l)

theorem cutoff_mono (T : Set (V →ₗ[ℝ] ℝ)) (x : V) :
    Monotone (fun n => cutoff T n x) := by
  intro i j h
  refine cutoff_le (below_cutoff (Or.inl rfl)) ?_
  rintro a ⟨p,e,m,l,d⟩
  refine below_cutoff (Or.inr ⟨p,e,m,?_,d⟩)
  intro g b k
  exact (l g b k).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr h) (sub_nonneg.mpr k.le))

theorem cutoff_converges (h : ∀ e ∈ atoms V, GapAt T e) (x : V) :
    Tendsto (fun n => cutoff T n x) atTop (𝓝 (coefficient x)) := by
  apply tendsto_order.2
  constructor
  · intro a l
    rcases lt_or_ge a 0 with p|p
    · exact Eventually.of_forall fun n => p.trans_le (below_cutoff (Or.inl rfl))
    obtain ⟨s,⟨u,e,m,b⟩,r⟩ := coeff_gt p l
    obtain ⟨d,k,w⟩ := h e m
    obtain ⟨N,H⟩ := exists_nat_gt (1/(1-d))
    filter_upwards [eventually_ge_atTop N] with n A
    refine r.trans_le (below_cutoff (Or.inr ⟨u,e,m,?_,b⟩))
    intro g q E
    exact ((div_lt_iff₀ (sub_pos.mpr k)).mp H).le.trans
      (mul_le_mul (Nat.cast_le.mpr A) (by linarith [w g q E])
        (sub_nonneg.mpr k.le) (Nat.cast_nonneg _))
  intro a l
  exact Eventually.of_forall fun n => lt_of_le_of_lt
    (cutoff_le (coeff_pos x) (fun _ m => adm_coeff (restricted_adm m))) l

end
end InfiniteFamilies.Coordinate.OrderedPairs
