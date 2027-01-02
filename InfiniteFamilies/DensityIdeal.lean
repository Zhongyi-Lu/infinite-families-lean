import InfiniteFamilies.DensitySmall
import InfiniteFamilies.DensityEstimate

/-! Coordinate no-c₀ representation for disjoint blocks with
nonpathological submeasures, beyond the F-sigma classification. -/

namespace InfiniteFamilies.Coordinate.Density
open Finset
open scoped Classical
noncomputable section

variable {D : ℕ → Finset ℕ} {W : ℕ → Set (ℕ → ℝ)} {A : Set ℕ}

theorem copy (hd : Apart D) (large : ¬ Small D W A) : ContainsC0 (tests D W) A := by
  unfold Small at large
  push Not at large
  obtain ⟨δ,pos,big⟩ := large
  let s (i : ℕ) := (D i).filter (· ∈ A)
  obtain ⟨p,inc,good,late⟩ :=
    choose_late hd (fun i => ∃ w ∈ W i, δ < mass (s i) w) big
  choose w hw high using good
  let d (i) := mass (s (p i)) (w i)
  have dp (i) : 0 < d i := pos.trans (high i)
  let v (i) := (d i)⁻¹ • w i
  have one (i) : mass (s (p i)) (v i) = 1 := by
    unfold v
    rw [mass_smul,abs_of_pos (inv_pos.mpr (dp i))]
    exact inv_mul_cancel₀ (dp i).ne'
  have sub (i) : s (p i) ⊆ D (p i) := filter_subset _ _
  apply (matrix_iff (full hd W) _).mpr
  refine ⟨fun i => s (p i),v,1 + δ⁻¹,1/2,by positivity,by norm_num,
    fun i => oneBlock hd (sub i),fun _ _ h => (mem_filter.mp h).2,
    fun i => by rw [one]; norm_num,?_,?_⟩
  · exact fun i j lt x hx y hy => late _ _ lt x (sub i hx) y (sub j hy)
  intro t ht n
  apply cost (inv_pos.mpr pos) inc
  · exact fun i => (mass_mono _ inter_subset_right).trans_eq (one i)
  intro i j lt pay
  have hit : (t ∩ D (p i)).Nonempty := by
    by_contra! eq
    have e : t ∩ s (p i) = ∅ :=
      by
        apply Finset.Subset.antisymm _ (empty_subset _)
        rw [← eq]
        exact inter_subset_inter_left (sub i)
    simp [e,mass] at pay
  unfold v
  rw [mass_smul,abs_of_pos (inv_pos.mpr (dp j))]
  exact mul_le_mul (inv_anti₀ pos (high j).le)
    ((mass_mono _ (inter_subset_inter_left (sub j))).trans (ht _ _ (inc lt) hit _ (hw j)))
    (mass_nonneg _ _) (by positivity)

theorem small_iff (hd : Apart D) (W : ℕ → Set (ℕ → ℝ)) (A : Set ℕ) :
    Small D W A ↔ ¬ HasCopy (full hd W) A := by
  rw [← contains_iff]
  exact ⟨no_copy hd,fun h => by_contra fun bad => h (copy hd bad)⟩

theorem represent (hd : Apart D) (W : ℕ → Set (ℕ → ℝ)) :
    ByNoCopy {A | Small D W A} :=
  ⟨_,full hd W,small_iff hd W⟩

end
end InfiniteFamilies.Coordinate.Density
