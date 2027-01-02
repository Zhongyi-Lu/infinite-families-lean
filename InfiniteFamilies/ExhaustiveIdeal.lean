import InfiniteFamilies.SingleSupport
import InfiniteFamilies.ExhaustionCode
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Ideal axioms, definability and diagonalization for exhaustive ideals. -/

namespace InfiniteFamilies.Coordinate
open Finset Filter Topology
open scoped Classical
noncomputable section

open MeasureTheory
variable {φ : SubmeasureCode} {A B : Set ℕ}

/-- Proper analytic P-ideal, using the product topology on Boolean indicators. -/
structure AnalyticPIdeal (I : Set (Set ℕ)) : Prop where
  proper : Set.univ ∉ I
  finite : ∀ A : Set ℕ, A.Finite → A ∈ I
  downward : ∀ A ∈ I, ∀ B ⊆ A, B ∈ I
  join : ∀ A ∈ I, ∀ B ∈ I, A ∪ B ∈ I
  diagonal : ∀ f : ℕ → Set ℕ, (∀ i, f i ∈ I) → ∃ B ∈ I, ∀ i, (f i \ B).Finite
  analytic : AnalyticSet (supportSpace I)

theorem ExhCode.down (h : ExhCode φ A) (sub : B ⊆ A) : ExhCode φ B := by
  intro ε p
  obtain ⟨N,b⟩ := h ε p
  exact ⟨N,fun s hs => b s (hs.trans sub)⟩

theorem ExhCode.of_finite (h : A.Finite) : ExhCode φ A := by
  obtain ⟨m,b⟩ := h.bddAbove
  intro ε p
  refine ⟨m+1,fun s sub late => ?_⟩
  have e : s = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi =>
    (Nat.not_succ_le_self m) ((late i hi).trans (b (sub hi)))
  rw [e,φ.zero]
  exact p.le

theorem ExhCode.join (a : ExhCode φ A) (b : ExhCode φ B) : ExhCode φ (A ∪ B) := by
  intro ε p
  obtain ⟨n,u⟩ := a _ (half_pos p)
  obtain ⟨m,v⟩ := b _ (half_pos p)
  refine ⟨max n m,fun s sub late => ?_⟩
  have h : s ⊆ s.filter (· ∈ A) ∪ s.filter (· ∈ B) := by
    intro i hi
    rcases sub hi with l|r
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hi,l⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hi,r⟩))
  apply (φ.mono h).trans
  apply (φ.union _ _).trans
  exact (add_le_add (u _ (fun _ hx => (mem_filter.mp hx).2)
    (fun i hx => (le_max_left _ _).trans (late i (mem_filter.mp hx).1)))
    (v _ (fun _ hx => (mem_filter.mp hx).2)
    (fun i hx => (le_max_right _ _).trans (late i (mem_filter.mp hx).1)))).trans_eq
      (add_halves ε)

def tailBall (φ : SubmeasureCode) (ε : ℝ) (N : ℕ) : Set Branch :=
  {a | ∀ s : Finset ℕ, (s : Set ℕ) ⊆ bits a → (∀ i ∈ s, N ≤ i) → φ.val s ≤ ε}

theorem closed_tailBall (φ : SubmeasureCode) (ε : ℝ) (N : ℕ) :
    IsClosed (tailBall φ ε N) := by
  apply isClosed_of_closure_subset
  intro a ha s sub late
  obtain ⟨b,hb,e⟩ := closure_iff_finite_agreement.mp ha _ s.finite_toSet
  exact hb s (fun i hi => (e i hi).trans (sub hi)) late

theorem exh_borel (φ : SubmeasureCode) :
    MeasurableSet (supportSpace {A | ExhCode φ A}) := by
  have eq : supportSpace {A | ExhCode φ A} =
      ⋂ n : ℕ, ⋃ N : ℕ, tailBall φ (1/((n:ℝ)+1)) N := by
    ext a
    change ExhCode φ (bits a) ↔ _
    simp only [Set.mem_iInter,Set.mem_iUnion]
    constructor
    · exact fun h n => h _ (by positivity)
    intro h ε p
    obtain ⟨n,gt⟩ := exists_nat_gt (1/ε)
    obtain ⟨N,b⟩ := h n
    refine ⟨N,fun s sub late => (b s sub late).trans ?_⟩
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ p).mp gt]
  rw [eq]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ =>
    (closed_tailBall _ _ _).measurableSet

end
end InfiniteFamilies.Coordinate
