import InfiniteFamilies.PairSpectrum

/-! Extract a positive extreme component from one endpoint of a segment. In particular, every point of the algebraic extreme hull has one. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {x y z : V}

def HasWeight (x : V) :=
  ∃ e ∈ atoms V, ∃ w : V, ‖w‖ ≤ 1 ∧
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ x = t • e + (1-t) • w

theorem weight_unit (m : HasWeight x) : ‖x‖ ≤ 1 := by
  obtain ⟨e,h,w,b,t,p,q,rfl⟩ := m
  rw [← dist_zero_right,← Metric.mem_closedBall]
  exact convex_closedBall (0:V) 1 h.1 (by rwa [Metric.mem_closedBall,dist_zero_right])
    p.le (sub_nonneg.mpr q) (by ring)

theorem from_residual {e : V} (m : e ∈ atoms V) (p : 0 < t) (q : t ≤ 1)
    (h : ‖x-t • e‖ ≤ 1-t) : HasWeight x := by
  rcases q.eq_or_lt with e'|d
  · subst t
    simp only [one_smul,sub_self,norm_le_zero_iff,sub_eq_zero] at h
    exact ⟨e,m,0,by simp,1,zero_lt_one,le_rfl,by simpa using h⟩
  have u := sub_pos.mpr d
  refine ⟨e,m,(1-t)⁻¹ • (x-t • e),?_,t,p,q,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos u,inv_mul_le_iff₀ u,mul_one]
    exact h
  rw [smul_inv_smul₀ u.ne']
  abel

theorem weight_mix (m : HasWeight x) (h : ‖y‖ ≤ 1)
    (p : 0 < a) (q : 0 ≤ b) (u : a+b=1) :
    HasWeight (a • x + b • y) := by
  obtain ⟨e,k,z,g,t,v,l,rfl⟩ := m
  have at1 : a*t ≤ 1 := (mul_le_of_le_one_right p.le l).trans (by linarith)
  refine from_residual k (mul_pos p v) at1 ?_
  rw [show a • (t • e + (1-t) • z) + b • y - (a*t) • e =
    (a*(1-t)) • z + b • y by module]
  refine (norm_add_le _ _).trans ?_
  have s := mul_nonneg p.le (sub_nonneg.mpr l)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg s,abs_of_nonneg q]
  linarith [mul_le_of_le_one_right s g,mul_le_of_le_one_right q h]

theorem weight_hull (m : x ∈ convexHull ℝ (atoms V)) : HasWeight x := by
  have d : atoms V ⊆ {y | HasWeight y} :=
    fun y h => ⟨y,h,0,by simp,1,zero_lt_one,le_rfl,by simp⟩
  have c : Convex ℝ {y : V | HasWeight y} := by
    intro x l y h a b u v w
    rcases u.eq_or_lt with e|e
    · subst a
      have p : b = 1 := by linarith
      simpa [p] using h
    exact weight_mix l (weight_unit h) e v w
  exact convexHull_min d c m

theorem weight_outside {x : X S} (m : ‖x‖ ≤ 1) (u : 1 < ‖block S j x‖) :
    HasWeight x := by
  obtain ⟨l,t,p,q,h⟩ := peak_profile m u
  obtain ⟨f,z,b,w,e⟩ := blend_split h
  rw [← e]
  exact weight_mix (weight_hull (peak_inside b l)) ((norm_view _).trans w) p
    (sub_nonneg.mpr q) (by ring)

end
end InfiniteFamilies.Coordinate.OrderedPairs
