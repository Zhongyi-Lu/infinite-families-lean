import InfiniteFamilies.CapacityLayers

/-! Pasting bounded dual data across independent blocks, with no loss of norm. -/
namespace InfiniteFamilies.Coordinate.Boundary
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {F : Set (Finset ℕ)} {hf : FullCover F} {s t : Finset ℕ} {i j n : ℕ}

open BlockMeasure
variable {P : Partition} {q k : ℕ} {u r : ℕ → ℕ}

def LocalBall (F : Set (Finset ℕ)) (s : Finset ℕ) (a : ℕ → ℝ) :=
  ∀ x : ℕ → ℝ, ∃ t ⊆ s, t ∈ F ∧ ∑ i ∈ s, |x i| * |a i| ≤ mass t x

theorem Independent.join (p : Independent F P) (hf : FullCover F)
    (t : ℕ → Finset ℕ) (d : ∀ j, t j ⊆ P.D j) (m : ∀ j, t j ∈ F)
    (s : Finset ℕ) : s.biUnion t ∈ F := by
  apply p
  intro j
  apply hf.2 _ (m j)
  intro i hi
  obtain ⟨b,a⟩ := mem_inter.mp hi
  obtain ⟨k,_,h⟩ := mem_biUnion.mp a
  rwa [unique i b (d k h)]

theorem Independent.paste (p : Independent F P) (hf : FullCover F) (a : ℕ → ℝ)
    (h : ∀ j, LocalBall F (P.D j) a) : Control hf a 1 := by
  intro x s
  let J := s.image (slot P)
  choose t d m b using fun j => h j x.val
  have sub : s ⊆ J.biUnion P.D := fun i hi =>
    mem_biUnion.mpr ⟨slot P i,mem_image_of_mem _ hi,in_slot P i⟩
  have pd : (J : Set ℕ).PairwiseDisjoint P.D := fun i _ j _ e => P.apart i j e
  have td : (J : Set ℕ).PairwiseDisjoint t := fun i _ j _ e =>
    Disjoint.mono (d i) (d j) (P.apart i j e)
  rw [one_mul]
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans ?_
  rw [sum_biUnion pd]
  refine (sum_le_sum (fun j _ => b j)).trans ?_
  have g := x.below _ (p.join hf t d m J)
  unfold mass at *
  rwa [sum_biUnion td] at g

theorem Independent.assemble (p : Independent F P) (hf : FullCover F)
    (a : ℕ → ℕ → ℝ) (h : ∀ j, LocalBall F (P.D j) (a j)) :
    ∃ f : Dual.Star hf, ‖f‖ ≤ 1 ∧ ∀ j, ∀ i ∈ P.D j, cf f i = a j i := by
  have z : Control hf (fun i => a (slot P i) i) 1 := by
    apply p.paste
    intro j x
    obtain ⟨t,d,m,b⟩ := h j x
    refine ⟨t,d,m,le_trans (le_of_eq (sum_congr rfl fun i hi => ?_)) b⟩
    simp only [slot_eq hi]
  refine ⟨functional z,op_le zero_le_one ?_,?_⟩
  · simpa only [funext (cf_functional z)] using z
  intro j i hi
  rw [cf_functional,slot_eq hi]

theorem local_test (f : Dual.Star hf) (b : ‖f‖ ≤ 1) (s) :
    LocalBall F s (cf f) := by
  intro x
  let J := s.powerset.filter (· ∈ F)
  have empty : (∅ : Finset ℕ) ∈ J :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),hf.2 _ (hf.1 0) ∅ (empty_subset _)⟩
  obtain ⟨t,m,d⟩ := exists_max_image J (fun t => mass t x) ⟨∅,empty⟩
  obtain ⟨a,c⟩ := mem_filter.mp m
  have l : ‖vec hf s x‖ ≤ mass t x := by
    rw [Space.norm_le_iff]
    intro v hv
    have e : mass v (vec hf s x).val = mass (v ∩ s) x := by
      simp only [mass,vec_val,apply_ite abs,abs_zero,← sum_filter,filter_mem_eq_inter]
    rw [e]
    exact d _ (mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,
      hf.2 _ hv _ inter_subset_left⟩)
  refine ⟨t,mem_powerset.mp a,c,?_⟩
  have g := (control f (vec hf s x) s).trans
    ((mul_le_of_le_one_left (norm_nonneg _) b).trans l)
  refine le_trans (le_of_eq (sum_congr rfl fun i hi => ?_)) g
  simp [vec_val,hi]

end
end InfiniteFamilies.Coordinate.Boundary
