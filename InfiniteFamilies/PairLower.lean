import InfiniteFamilies.PairMixture

/-! Transfer the full inscribed ball of an independent product to bounded sequences over one null-sequence factor. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

theorem peak_stage {f : Y S} (m : f ∈ stage S.cover n) (l : S.start ≤ j) :
    peak S j f ∈ averages (atoms (X S)) (n+1) := by
  induction n generalizing f with
  | zero =>
    obtain ⟨x,a,y,b,e⟩ := midpoint_extreme S.independent m
    rw [averages]
    exact ⟨_,peak_extreme a l,_,peak_extreme b l,by rw [e,map_add,map_smul,map_smul]; rfl⟩
  | succ n ih =>
    rw [stage] at m
    obtain ⟨x,a,y,b,rfl⟩ := m
    rw [averages]
    exact ⟨_,ih a,_,ih b,by unfold halfSum; rw [map_add,map_smul,map_smul]⟩

theorem sharp_depth (d : Radius S.cover α) (u : 0 < ε) :
    ∃ n, ∀ j ≥ S.start, ∀ f : Y S, ‖f‖ ≤ 1 →
      ∃ y ∈ averages (atoms (X S)) n, ‖α • peak S j f - y‖ < ε := by
  obtain ⟨n,c⟩ := common_depth S.independent d u
  refine ⟨n+1,fun j l f b => ?_⟩
  have h : ‖α • f‖ ≤ α := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg d.nonneg]
    exact mul_le_of_le_one_right d.nonneg b
  obtain ⟨g,m,t⟩ := c _ h
  refine ⟨_,peak_stage m l,?_⟩
  rw [← map_smul,← map_sub]
  exact (peak_bound _ _).trans_lt t

theorem uniform_blend (d : Radius S.cover α) (u : 0 < ε) :
    ∃ n, ∀ x : X S, ‖x‖ ≤ 1 →
      ∃ y ∈ averages (atoms (X S)) n, ‖α • x - y‖ < ε := by
  have v := half_pos u
  have e := half_pos v
  obtain ⟨n,c⟩ := sharp_depth d e
  obtain ⟨k,a⟩ := scalar_depth v
  refine ⟨n+k,fun x m => ?_⟩
  obtain ⟨j,l,t,p,q,f,z,b,h,r⟩ := single_split m
  obtain ⟨j',l',w⟩ := late_peak h e
  obtain ⟨g,i,s⟩ := c j l f b
  obtain ⟨g',i',s'⟩ := c j' l' _ h
  have y : ‖α • z - g'‖ < ε/2 := by
    have o : ‖α • z - α • peak S j' (view S z)‖ < ε/2/2 := by
      rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg d.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) d.le_one).trans_lt w
    exact (norm_sub_le_norm_sub_add_norm_sub _ (α • peak S j' (view S z)) _).trans_lt
      (by linarith)
  obtain ⟨g'',i'',s''⟩ := combine_avg p q (s.trans (half_lt_self v)) y i i' a
  refine ⟨g'',i'',?_⟩
  rw [← r,smul_add,smul_comm α t,smul_comm α (1-t)]
  linarith

theorem rows_lower (d : Radius S.cover α) :
    Metric.closedBall (0 : SequenceHull.Rows (X S)) α ⊆ body (SequenceHull.Rows (X S)) := by
  apply (sequence_criterion _ _).mpr
  intro ε u
  obtain ⟨n,c⟩ := uniform_blend d u
  refine ⟨n,fun x m => ?_⟩
  rcases d.nonneg.eq_or_lt with z|z
  · subst α
    have t := norm_le_zero_iff.mp m
    simpa [t] using c 0 (by simp)
  obtain ⟨y,b,e⟩ := c (α⁻¹ • x) (by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos z,inv_mul_le_iff₀ z,mul_one]; exact m)
  exact ⟨y,b,by rwa [smul_inv_smul₀ z.ne'] at e⟩

end
end InfiniteFamilies.Coordinate.OrderedPairs
