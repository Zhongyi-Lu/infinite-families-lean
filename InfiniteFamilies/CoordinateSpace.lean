import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Antichain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Card

/-!
Real coordinate descriptions of EXH and of an isomorphic copy of c₀.
Norm inequalities are expressed by their bounds on every finite test.
This avoids taking suprema of potentially unbounded sets of real numbers.
-/

namespace InfiniteFamilies.Coordinate
open Finset

variable {α : Type*}

/-- Absolute mass on one test set. -/
noncomputable def mass (s : Finset α) (x : α → ℝ) : ℝ := ∑ i ∈ s, |x i|

def Below (F : Set (Finset α)) (x : α → ℝ) (b : ℝ) : Prop :=
  ∀ s ∈ F, mass s x ≤ b

def FullCover (F : Set (Finset α)) : Prop :=
  (∀ x, {x} ∈ F) ∧ ∀ s ∈ F, ∀ t ⊆ s, t ∈ F

/-- Vanishing tails on a hereditary family. We only test faces outside a
finite set since intersecting any face with the tail again gives a face. -/
def Exhausts (F : Set (Finset α)) (x : α → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : Finset α, ∀ s ∈ F, Disjoint s d → mass s x ≤ ε

/-- The closed coordinate subspace, in the sequence model. -/
def InSubspace (F : Set (Finset α)) (H : Set α) (x : α → ℝ) : Prop :=
  (∀ i, i ∉ H → x i = 0) ∧ Exhausts F x

def NullSeq (a : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, |a i| ≤ ε

def SupLE (a : ℕ → ℝ) (b : ℝ) : Prop := ∀ i, |a i| ≤ b

/-- The linearity equations are required only on the domain in question. -/
def LinearOn {β : Type*} (P : (α → ℝ) → Prop) (T : (α → ℝ) → β → ℝ) : Prop :=
  (∀ a b, P a → P b → ∀ i, T (fun j => a j + b j) i = T a i + T b i) ∧
  ∀ c a, P a → ∀ i, T (fun j => c * a j) i = c * T a i

/-- An embedding of the full real null sequence space. We normalize the
inverse on the range to be contractive by scaling the forward map. -/
def Embeds (F : Set (Finset α)) (H : Set α) (C : ℝ) (T : (ℕ → ℝ) → α → ℝ) : Prop :=
  LinearOn NullSeq T ∧ (∀ a, NullSeq a → InSubspace F H (T a)) ∧
  (∀ a, NullSeq a → ∀ b : ℝ, SupLE a b → Below F (T a) (C*b)) ∧
  ∀ a, NullSeq a → ∀ b : ℝ, Below F (T a) b → SupLE a b

def ContainsC0 (F : Set (Finset α)) (H : Set α) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ T, Embeds F H C T

/-- A contractive left inverse into c₀. Its composition with the
embedding, in the other order, is a projection with bound C. -/
def Retract (F : Set (Finset α)) (H : Set α) (C : ℝ) : Prop :=
  ∃ T P, Embeds F H C T ∧ LinearOn (InSubspace F H) P ∧
    (∀ x, InSubspace F H x → NullSeq (P x)) ∧
    (∀ x, InSubspace F H x → ∀ b, Below F x b → SupLE (P x) b) ∧
    ∀ a, NullSeq a → P (T a) = a

theorem mass_nonneg (s : Finset α) (x : α → ℝ) : 0 ≤ mass s x :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem mass_mono {s t : Finset α} (x : α → ℝ) (h : s ⊆ t) : mass s x ≤ mass t x :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => abs_nonneg _

theorem mass_split [DecidableEq α] (s d : Finset α) (x : α → ℝ) :
    mass (s \ d) x + mass (s ∩ d) x = mass s x := by
  unfold mass
  rw [← sum_union (disjoint_sdiff_inter s d), sdiff_union_inter]

theorem mass_union [DecidableEq α] {s t : Finset α} (h : Disjoint s t) (x : α → ℝ) :
    mass (s ∪ t) x = mass s x + mass t x := by
  unfold mass
  exact sum_union h

theorem mass_le_card {s : Finset α} {x : α → ℝ} {b : ℝ} (h : ∀ i ∈ s, |x i| ≤ b) :
    mass s x ≤ (s.card : ℝ)*b := by
  simpa [mass, nsmul_eq_mul] using sum_le_card_nsmul s (fun i => |x i|) b h

theorem exhausts_bounded {F : Set (Finset α)} (hf : FullCover F)
    {x : α → ℝ} (hx : Exhausts F x) : ∃ b, Below F x b := by
  classical
  obtain ⟨d,hd⟩ := hx 1 one_pos
  refine ⟨1 + mass d x,fun s hs => ?_⟩
  rw [← mass_split s d]
  exact add_le_add (hd _ (hf.2 _ hs _ sdiff_subset) sdiff_disjoint)
    (mass_mono _ inter_subset_right)

theorem nullSeq_bounded {a : ℕ → ℝ} (ha : NullSeq a) : ∃ b, SupLE a b := by
  obtain ⟨N,hN⟩ := ha 1 one_pos
  refine ⟨1 + mass (range N) a,fun i => ?_⟩
  rcases lt_or_ge i N with lt | ge
  · exact le_trans (single_le_sum (f := fun i => |a i|) (fun _ _ => abs_nonneg _)
      (mem_range.mpr lt)) (le_add_of_nonneg_left zero_le_one)
  · exact (hN i ge).trans (le_add_of_nonneg_right (mass_nonneg _ _))

end InfiniteFamilies.Coordinate
