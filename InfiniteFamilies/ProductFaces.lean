import InfiniteFamilies.FinitePartition

/-! Independent choices in the blocks of an arbitrary finite partition. -/
namespace InfiniteFamilies.Coordinate.Boundary
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {F : Set (Finset ℕ)} {hf : FullCover F} {s t : Finset ℕ} {i j n : ℕ}

open BlockMeasure
variable {P : Partition} {A : Set ℕ} {k : ℕ}

def Independent (F : Set (Finset ℕ)) (P : Partition) : Prop :=
  ∀ s : Finset ℕ, (∀ j, P.D j ∩ s ∈ F) → s ∈ F

def slot (P : Partition) (i : ℕ) := (P.covers i).choose

theorem in_slot (P : Partition) (i) : i ∈ P.D (slot P i) := (P.covers i).choose_spec

theorem slot_eq (m : i ∈ P.D j) : slot P i = j := unique i (in_slot P _) m

theorem mem_slot (P : Partition) (i j) : slot P i = j ↔ i ∈ P.D j :=
  ⟨fun h => h ▸ in_slot P i,slot_eq⟩

def Colors (F : Set (Finset ℕ)) (k : ℕ) : Prop :=
  ∃ E : ℕ → Set ℕ, (∀ l < k, Face F (E l)) ∧ ∀ i, ∃ l < k, i ∈ E l

theorem Colors.mass_bound (c : Colors F k) (x : Dual.X hf) (s : Finset ℕ) :
    mass s x.val ≤ (k:ℝ) * ‖x‖ := by
  obtain ⟨E,b,d⟩ := c
  let u (l i : ℕ) := if i ∈ E l then |x.val i| else 0
  have one (i : ℕ) : |x.val i| ≤ ∑ l ∈ range k, u l i := by
    obtain ⟨l,lt,m⟩ := d i
    have pos (l) (_ : l ∈ range k) : 0 ≤ u l i := by unfold u; split <;> simp
    simpa [u,m] using single_le_sum pos (mem_range.mpr lt)
  have two (l) (lt : l ∈ range k) : ∑ i ∈ s, u l i ≤ ‖x‖ := by
    unfold u
    rw [← sum_filter]
    exact x.below _ (b l (mem_range.mp lt) _ fun _ hi => (mem_filter.mp hi).2)
  refine (sum_le_sum (s := s) fun i _ => one i).trans ?_
  rw [sum_comm]
  simpa using (sum_le_sum two)

theorem Colors.op_bound (c : Colors F k) {f : Dual.Star hf} {δ : ℝ}
    (p : 0 ≤ δ) (h : ∀ i, |cf f i| ≤ δ) : ‖f‖ ≤ (k:ℝ)*δ := by
  refine op_le (by positivity) fun x s => ?_
  calc
    _ ≤ ∑ i ∈ s, |x.val i| * δ :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
    _ = mass s x.val * δ := (sum_mul _ _ _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_right (c.mass_bound x s) p).trans_eq (by ring)

end
end InfiniteFamilies.Coordinate.Boundary
