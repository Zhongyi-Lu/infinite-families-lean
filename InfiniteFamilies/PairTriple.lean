import InfiniteFamilies.PairWeights

/-! Three simultaneous unit blocks forbid a positive extreme component. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

def Triple (x : X S) :=
  ∃ i j k, i < j ∧ j < k ∧ ‖block S i x‖ = 1 ∧ ‖block S j x‖ = 1 ∧ ‖block S k x‖ = 1

def tight (x : X S) (i j : ℕ) :=
  ‖block S i x‖ + weight S i * ‖block S j x‖ = 1 + weight S i

theorem tight_unit {x : X S} (m : ‖block S i x‖ = 1) (d : ‖block S j x‖ = 1) :
    tight x i j := by simp [tight,m,d]

theorem tight_endpoint {x y : X S} (m : ‖x‖ ≤ 1) (d : ‖y‖ ≤ 1)
    (p : 0 < a) (q : 0 ≤ b) (u : a+b=1) (l : i < j)
    (h : tight (a • x + b • y) i j) : tight x i j := by
  have r (k) : ‖block S k (a • x + b • y)‖ ≤ a * ‖block S k x‖ + b * ‖block S k y‖ := by
    rw [map_add,map_smul,map_smul]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos p,abs_of_nonneg q])
  unfold tight
  apply le_antisymm (pair_bound m l)
  unfold tight at h
  by_contra! w
  linarith [r i, mul_le_mul_of_nonneg_left (r j) (wp S i).le,
    mul_lt_mul_of_pos_left w p,mul_le_mul_of_nonneg_left (pair_bound d l) q,
    congrArg (fun t => t * (1 + weight S i)) u]

theorem small_off (S : Model) (h : i ≠ k) : amplitude S k i < 1 := by
  unfold amplitude
  split_ifs <;> nlinarith [wp S i,wp S k]

theorem touches_peak {f : Y S} (m : f ∈ extremes S.cover)
    (h : tight (peak S k f) i j) : i = k ∨ j = k := by
  unfold tight at h
  rw [peak_at,peak_at,norm_smul,norm_smul,component_one m,component_one m,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (amp_nonneg _ _ _),
    abs_of_nonneg (amp_nonneg _ _ _)] at h
  by_contra! e
  linarith [small_off S e.1,mul_lt_mul_of_pos_left (small_off S e.2) (wp S i)]

theorem no_three {x : X S} (m : x ∈ atoms (X S)) (a : i < j) (b : j < k)
    (h : tight x i j) (d : tight x i k) (v : tight x j k) : False := by
  obtain ⟨n,_,f,u,rfl⟩ := atom_iff.mp m
  have w := touches_peak u h
  have q := touches_peak u d
  have e := touches_peak u v
  omega

theorem excludes_triple {x : X S} (m : HasWeight x) : ¬ Triple x := by
  obtain ⟨e,u,w,d,t,p,q,rfl⟩ := m
  rintro ⟨i,j,k,a,b,l,v,h⟩
  have z : ‖e‖ ≤ 1 := by simpa [Metric.mem_closedBall] using u.1
  have f {i j : ℕ} := tight_endpoint (i := i) (j := j) z d p (sub_nonneg.mpr q) (by ring)
  exact no_three u a b (f a (tight_unit l v)) (f (a.trans b) (tight_unit l h))
    (f b (tight_unit v h))

end
end InfiniteFamilies.Coordinate.OrderedPairs
