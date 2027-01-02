import InfiniteFamilies.ExhaustiveDiagonal
import InfiniteFamilies.BoundedTails

/-! No reference to a Banach space in the compatibility condition.
Each positive set gets its own sequence of packets and its own charge.
The bounds for one charge must work on packets from every sequence. -/

namespace InfiniteFamilies.Coordinate
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Packets
variable {φ : SubmeasureCode} {K F : Set (Finset ℕ)} {A : Set ℕ} {x : ℕ → ℝ}

abbrev Positive (φ : SubmeasureCode) := {A : Set ℕ // ¬ ExhCode φ A}

def Controlled (φ : SubmeasureCode) (K : Set (Finset ℕ)) (x : ℕ → ℝ) : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ t ∈ K, mass t x ≤ C) ∧
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ t ∈ K, ∀ u ⊆ t, (∀ i ∈ u, N ≤ i) → φ.val u ≤ δ → mass u x ≤ ε

def Compatible (φ : SubmeasureCode) : Prop :=
  ∃ s : Positive φ → ℕ → Finset ℕ,
    ∀ a : Positive φ, ∃ x : ℕ → ℝ, ∃ ε : ℝ, 0 < ε ∧
      (∀ n, (s a n : Set ℕ) ⊆ a.val ∧ (∀ i ∈ s a n, n ≤ i) ∧ ε < mass (s a n) x) ∧
      Controlled φ (insert ∅ {t | ∃ b n, t = s b n}) x

theorem mask (A : Set ℕ) (x : ℕ → ℝ) (s : Finset ℕ) :
    mass s (A.indicator x) = mass (s.filter (· ∈ A)) x := by
  rw [mass,mass,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ A <;> simp [Set.indicator,h]

theorem mask_eq {s : Finset ℕ} (sub : ∀ i ∈ s, i ∈ A) (x : ℕ → ℝ) : mass s (A.indicator x) = mass s x := by
  rw [mask,filter_true_of_mem sub]

/-- The cutoff is essential when the code has null atoms. -/
theorem control_of_tight (hf : FullCover F)
    (small : ∀ B, ExhCode φ B → Tight F B)
    (bd : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ F, mass t x ≤ C) :
    Controlled φ F x := by
  refine ⟨bd,fun ε p => ?_⟩
  obtain ⟨C,_,b⟩ := bd
  by_contra! fail
  have ex (n) : ∃ s ∈ F, (∀ i ∈ s, n ≤ i) ∧ φ.val s ≤ dropBudget n ∧ ε < mass s x := by
    obtain ⟨t,ht,u,hu,late,a,large⟩ := fail _ (drop_pos n) n
    exact ⟨u,hf.2 t ht u hu,late,a,large⟩
  choose s mem late tiny big using ex
  obtain ⟨d,le⟩ := small _ (exh_union tiny) x C (fun t ht _ => b t ht) ε p
  let n := d.sup id + 1
  apply (big n).not_ge
  apply le _ (mem n) (fun _ hi => ⟨n,hi⟩)
  exact disjoint_left.mpr fun i hi hd =>
    (Nat.not_succ_le_self _) ((late n i hi).trans (le_sup (f := id) hd))

theorem compatible_of_rep (rep : ByNoCopy {A | ExhCode φ A}) : Compatible φ := by
  obtain ⟨F,hf,eq⟩ := rep
  have iff (A) : ExhCode φ A ↔ Tight F A := by
    rw [tight_iff hf,contains_iff hf]
    exact eq A
  have ex (a : Positive φ) : ∃ (s : ℕ → Finset ℕ) (x : ℕ → ℝ) (ε : ℝ),
      0 < ε ∧ (∀ n, s n ∈ F) ∧
      (∀ n, (s n : Set ℕ) ⊆ a.val ∧ (∀ i ∈ s n, n ≤ i) ∧ ε < mass (s n) x) ∧
      Controlled φ F x := by
    have h : ¬ Tight F a.val := mt (iff _).mpr a.property
    unfold Tight at h
    push Not at h
    obtain ⟨x,b,bound,ε,p,bad⟩ := h
    choose s mem sub dis large using fun n => bad (range n)
    refine ⟨s,a.val.indicator x,ε,p,mem,fun n => ⟨sub n,?_,?_⟩,?_⟩
    · exact fun _ hi => le_of_not_gt (fun lt => disjoint_left.mp (dis n) hi (mem_range.mpr lt))
    · rw [mask_eq (fun i hi => sub n hi)]
      exact large n
    refine control_of_tight hf (fun B => (iff B).mp) ⟨max b 1,by positivity,fun t ht => ?_⟩
    rw [mask]
    exact (bound _ (hf.2 _ ht _ (filter_subset _ _)) (fun _ hi => (mem_filter.mp hi).2)).trans
      (le_max_left _ _)
  choose s x ε pos mem big ctrl using ex
  have sub : insert ∅ {t | ∃ b n, t = s b n} ⊆ F := by
    rintro t (rfl | ⟨b,n,rfl⟩)
    · exact hf.2 _ (hf.1 0) _ (empty_subset _)
    exact mem b n
  refine ⟨s,fun a => ⟨x a,ε a,pos a,big a,?_⟩⟩
  obtain ⟨⟨C,p,b⟩,ac⟩ := ctrl a
  refine ⟨⟨C,p,fun t ht => b t (sub ht)⟩,fun r pr => ?_⟩
  obtain ⟨δ,pd,N,h⟩ := ac r pr
  exact ⟨δ,pd,N,fun t ht => h t (sub ht)⟩

end Packets
end
end InfiniteFamilies.Coordinate
