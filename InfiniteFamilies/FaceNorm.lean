import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Compare finite-support combinatorial norms when every new face is
covered by two old faces. A single new edge gives equality.
-/

namespace InfiniteFamilies
open scoped Classical

/-- Absolute mass of one face after restriction to the finite coordinate set D. -/
noncomputable def faceMass (D : Finset ℕ) (w : ℕ → ℝ) (a : Set ℕ) : ℝ :=
  ∑ i ∈ D, if i ∈ a then |w i| else 0

/-- The combinatorial functional on the restriction of w to D. -/
noncomputable def faceNorm (K : Set (Set ℕ)) (D : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  sSup (faceMass D w '' K)

variable {K H : Set (Set ℕ)} {a b t : Set ℕ}

private theorem faceMass_le_total (D : Finset ℕ) (w : ℕ → ℝ) (a : Set ℕ) :
    faceMass D w a ≤ ∑ i ∈ D, |w i| := by
  exact Finset.sum_le_sum fun i _ => by split <;> simp [abs_nonneg]

private theorem faceMass_le_norm (ha : a ∈ K) (D : Finset ℕ) (w : ℕ → ℝ) :
    faceMass D w a ≤ faceNorm K D w := by
  apply le_csSup _ (Set.mem_image_of_mem (faceMass D w) ha)
  refine ⟨∑ i ∈ D, |w i|, ?_⟩
  rintro _ ⟨s,_,rfl⟩
  exact faceMass_le_total D w s

theorem faceNorm_nonneg (ne : K.Nonempty) (D : Finset ℕ) (w : ℕ → ℝ) :
    0 ≤ faceNorm K D w := by
  obtain ⟨s,hs⟩ := ne
  refine le_trans ?_ (faceMass_le_norm hs D w)
  exact Finset.sum_nonneg fun i _ => by split <;> simp [abs_nonneg]

private theorem faceMass_cover (cover : t ⊆ a ∪ b) (D : Finset ℕ) (w : ℕ → ℝ) :
    faceMass D w t ≤ faceMass D w a + faceMass D w b := by
  unfold faceMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hit : i ∈ t
  · rcases cover hit with left|right
    · by_cases hb : i ∈ b <;> simp [hit,left,hb,abs_nonneg]
    · by_cases ha : i ∈ a <;> simp [hit,right,ha,abs_nonneg]
  simp only [ite_eq_right hit]
  exact add_nonneg (by split <;> simp [abs_nonneg]) (by split <;> simp [abs_nonneg])

/-- Enlarging the family increases the functional by a factor of at most
two if every new face is covered by two old faces. -/
theorem faceNorm_of_two_cover (ne : K.Nonempty) (sub : K ⊆ H)
    (cover : ∀ t ∈ H, ∃ a ∈ K, ∃ b ∈ K, t ⊆ a ∪ b) (D : Finset ℕ) (w : ℕ → ℝ) :
    faceNorm K D w ≤ faceNorm H D w ∧ faceNorm H D w ≤ 2 * faceNorm K D w := by
  constructor
  · refine csSup_le (ne.image _) ?_
    rintro _ ⟨a,ha,rfl⟩
    exact faceMass_le_norm (sub ha) D w
  rw [two_mul]
  refine csSup_le ((ne.mono sub).image _) ?_
  rintro _ ⟨s,hs,rfl⟩
  obtain ⟨a,ha,b,hb,le⟩ := cover s hs
  exact (faceMass_cover le D w).trans
    (add_le_add (faceMass_le_norm ha D w) (faceMass_le_norm hb D w))

/-- On a new edge the indicator vector has old norm one and new norm two. -/
theorem faceNorm_sharp_of_new_pair
    (down : ∀ s ∈ K, ∀ t : Set ℕ, t ⊆ s → t ∈ K) (single : ∀ i : ℕ, {i} ∈ K)
    {x y : ℕ} (old : ({x,y} : Set ℕ) ∉ K) (fresh : ({x,y} : Set ℕ) ∈ H) :
    let D : Finset ℕ := {x,y}
    let w : ℕ → ℝ := fun i => if i ∈ D then 1 else 0
    D.card = 2 ∧ (∀ i ∉ D, w i = 0) ∧ faceNorm K D w = 1 ∧ faceNorm H D w = 2 := by
  intro D w
  have ne : x ≠ y := by rintro rfl; exact old (by simpa using single x)
  have mass (s : Set ℕ) : faceMass D w s =
      (if x ∈ s then (1 : ℝ) else 0) + (if y ∈ s then 1 else 0) := by
    simp [faceMass,D,w,Finset.sum_pair ne,ne]
  refine ⟨by simp [D,ne],fun i hi => ite_eq_right hi,le_antisymm ?_ ?_,le_antisymm ?_ ?_⟩
  · refine csSup_le ((show K.Nonempty from ⟨_,single x⟩).image _) ?_
    rintro _ ⟨s,hs,rfl⟩
    rw [mass]
    by_cases hx : x ∈ s
    · have hy : y ∉ s := fun h =>
        old (down _ hs _ (Set.insert_subset hx (Set.singleton_subset_iff.mpr h)))
      simp [hx,hy]
    by_cases hy : y ∈ s <;> simp [hx,hy]
  · simpa [mass,ne.symm] using faceMass_le_norm (single x) D w
  · refine csSup_le ((show H.Nonempty from ⟨_,fresh⟩).image _) ?_
    rintro _ ⟨s,_,rfl⟩
    refine (faceMass_le_total D w s).trans_eq ?_
    simp [D,w,Finset.sum_pair ne,ne,one_add_one_eq_two]
  simpa [mass,one_add_one_eq_two] using faceMass_le_norm fresh D w

end InfiniteFamilies
