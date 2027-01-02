import InfiniteFamilies.ExtremeSplit

/-! Hahn–Banach on a finite sup product forces an extreme functional
to vanish on the kernel of at least one coordinate map. -/
namespace InfiniteFamilies.Coordinate.StarBoundary
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {n i j : ℕ} {s t : Finset ℕ}

variable {ι : Type} [Fintype ι]

theorem extend (L : X →ₗᵢ[ℝ] (ι → X)) (f : Y) (h : f ∈ ball) :
    ∃ g : (ι → X) →L[ℝ] ℝ, ‖g‖ ≤ 1 ∧ ∀ x, g (L x) = f x := by
  let e := L.equivRange
  let u := f.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨g,a,b⟩ := exists_extension_norm_eq _ u
  refine ⟨g,b.le.trans ?_,fun x => ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound u zero_le_one
    intro y
    change ‖f (e.symm y)‖ ≤ _
    exact (f.le_opNorm _).trans (mul_le_mul ((mem_ball _).mp h) (e.symm.norm_map y).le
      (norm_nonneg _) zero_le_one)
  have z : g (L x) = f (e.symm (e x)) := a (e x)
  exact z.trans (by rw [e.symm_apply_apply])

def keep (i : ι) (x : ι → X) (j : ι) : X := if j = i then x j else 0

theorem keep_le (i : ι) (x : ι → X) : ‖keep i x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro j
  unfold keep
  split
  · exact norm_le_pi_norm _ _
  simp

def piece (L : X →ₗᵢ[ℝ] (ι → X)) (i : ι) : X →L[ℝ] (ι → X) :=
  LinearMap.mkContinuous
    { toFun := fun x => keep i (L x)
      map_add' := by
        intro x y
        funext j
        simp only [keep,map_add,Pi.add_apply]
        split <;> simp
      map_smul' := by
        intro c x
        funext j
        simp only [keep,map_smul,Pi.smul_apply,RingHom.id_apply]
        split <;> simp } 1
    (fun x => (keep_le _ _).trans_eq (by simp))

theorem extreme_kernel {f : Y} (ext : f ∈ ball.extremePoints ℝ)
    (L : X →ₗᵢ[ℝ] (ι → X)) (v : ι → X)
    (z : ∀ i, L (v i) i = 0) (p : ∀ i, f (v i) ≠ 0) : f = 0 := by
  obtain ⟨g,h,a⟩ := extend L f ext.1
  have kill (i : ι) : g.comp (piece L i) = 0 := by
    let u := piece L i
    let w := L.toContinuousLinearMap - u
    have mix (x y : X) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖u x + w y‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      change ‖keep i (L x) j + (L y j - keep i (L y) j)‖ ≤ 1
      by_cases e : j = i
      · simpa [keep,e] using (norm_le_pi_norm (L x) j).trans ((L.norm_map _).le.trans hx)
      simpa [keep,e] using (norm_le_pi_norm (L y) j).trans ((L.norm_map _).le.trans hy)
    refine split_zero (v := g.comp w) ext ?_ (sum_bound _ _ ?_) _ (p i) ?_
    · apply ContinuousLinearMap.ext
      intro x
      change g (u x) + g (L x - u x) = f x
      rw [map_sub,add_sub_cancel,a]
    · intro x y hx hy
      change g (u x) + g (w y) ≤ 1
      rw [← map_add]
      apply (le_abs_self _).trans
      rw [← Real.norm_eq_abs]
      exact (g.le_opNorm _).trans ((mul_le_mul h (mix _ _ hx hy) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    have t : piece L i (v i) = 0 := by
      funext j
      change keep i (L (v i)) j = 0
      by_cases e : j = i <;> simp [keep,e,z]
    change g (piece L i (v i)) = 0
    rw [t,map_zero]
  apply ContinuousLinearMap.ext
  intro x
  have e : L x = ∑ i, piece L i x := by
    funext j
    rw [Finset.sum_apply]
    change L x j = ∑ i, if j = i then L x j else 0
    simp
  change f x = 0
  rw [← a,e,map_sum]
  exact sum_eq_zero fun i _ => show (g.comp (piece L i)) x = 0 by rw [kill]; rfl

end
end InfiniteFamilies.Coordinate.StarBoundary
