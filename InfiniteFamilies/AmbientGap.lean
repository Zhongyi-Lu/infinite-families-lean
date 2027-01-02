import InfiniteFamilies.QuotaRadius

/-! Outer approximation and support of the norm-closed extreme hull in real normed spaces. -/
namespace InfiniteFamilies.Coordinate.SequenceHull
open Finset Filter Topology
open scoped Classical
noncomputable section
open Sections
open scoped ENNReal
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {n j : ℕ} {α ε : ℝ}

def absorbs (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (α : ℝ) :=
  ∀ f : X, ‖f‖ ≤ 1 → α • f ∈ body X

structure Optimal (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (α : ℝ) : Prop where
  zero : (0:X) ∈ body X
  nonneg : 0 ≤ α
  le_one : α ≤ 1
  inside : absorbs X α
  largest : ∀ t, absorbs X t → t ≤ α

theorem atom_neg {x : X} (m : x ∈ atoms X) : -x ∈ atoms X := by
  have s (u : X) (h : u ∈ Metric.closedBall 0 1) : -u ∈ Metric.closedBall 0 1 := by
    simpa [Metric.mem_closedBall] using h
  refine mem_extremePoints.mpr ⟨s _ m.1,?_⟩
  rintro u h v d ⟨a,b,p,q,w,e⟩
  have t : x ∈ openSegment ℝ (-u) (-v) := by
    refine ⟨a,b,p,q,w,?_⟩
    rw [smul_neg,smul_neg,← neg_add,e,neg_neg]
  obtain ⟨i,j⟩ := (mem_extremePoints.mp m).2 _ (s u h) _ (s v d) t
  exact ⟨neg_eq_iff_eq_neg.mp i,neg_eq_iff_eq_neg.mp j⟩

theorem avg_neg {x : X} (m : x ∈ averages (atoms X) n) : -x ∈ averages (atoms X) n := by
  induction n generalizing x with
  | zero => exact atom_neg m
  | succ n ih =>
    rw [averages] at *
    obtain ⟨u,h,v,d,rfl⟩ := m
    exact ⟨_,ih h,_,ih d,by unfold halfSum; module⟩

theorem body_neg {x : X} (m : x ∈ body X) : -x ∈ body X := by
  have c : IsClosed (body X) := isClosed_closure
  have v : Convex ℝ (body X) := (convex_convexHull ℝ _).closure
  have h : Convex ℝ {x : X | -x ∈ body X} := by
    intro u a w b r s p q e
    change -(r • u + s • w) ∈ body X
    rw [neg_add,← smul_neg,← smul_neg]
    exact v a b p q e
  have d : atoms X ⊆ {x : X | -x ∈ body X} :=
    fun _ l => subset_closure (subset_convexHull ℝ _ (atom_neg l))
  exact closure_minimal (convexHull_min d h) (c.preimage continuous_neg) m

variable {M β δ : ℝ}

theorem outer_iteration (r : Optimal X α) (p : 0 < β) (d : 0 < δ) (e : δ < 1)
    (step : ∀ f : X, ‖f‖ ≤ 1 → ∃ g ∈ body X, ∃ y : X, ‖y‖ ≤ 1 ∧
      β • f = δ • g + (1-δ) • (β • y)) (n : ℕ) (b : ‖f‖ ≤ 1) :
    ∃ g ∈ body X, ‖β • f - g‖ ≤ (1-δ)^n * β := by
  induction n generalizing f with
  | zero =>
    refine ⟨0,r.zero,?_⟩
    rw [sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos p,pow_zero,one_mul]
    exact mul_le_of_le_one_right p.le b
  | succ n ih =>
    obtain ⟨g,u,y,m,t⟩ := step f b
    obtain ⟨z,h,l⟩ := ih m
    have q := sub_pos.mpr e
    refine ⟨_,(convex_convexHull ℝ (atoms X)).closure u h d.le q.le (show δ+(1-δ)=1 by ring),?_⟩
    rw [t,add_sub_add_left_eq_sub,← smul_sub (1-δ) (β • y) z,norm_smul,Real.norm_eq_abs,
      abs_of_pos q,pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left l q.le

theorem ambient_gap (r : Optimal X α) (p : α < β) (u : β < M) :
    ∃ f : X, ‖f‖ ≤ 1 ∧ ∀ g ∈ body X, M-β < ‖M • f - g‖ := by
  by_contra! h
  have a := r.nonneg.trans_lt p
  have b := a.trans u
  have d := div_pos a b
  have e := (div_lt_one b).mpr u
  have l := sub_pos.mpr u
  have step : ∀ f : X, ‖f‖ ≤ 1 → ∃ g ∈ body X, ∃ y : X, ‖y‖ ≤ 1 ∧
      β • f = (β/M) • g + (1-β/M) • (β • y) := by
    intro f m
    obtain ⟨g,j,k⟩ := h f m
    refine ⟨g,j,(M-β)⁻¹ • (M • f - g),?_,?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos l,inv_mul_le_iff₀ l,mul_one]
      exact k
    rw [smul_smul β,smul_smul (1-β/M),
      show (1-β/M)*(β*(M-β)⁻¹)=β/M by field_simp,
      ← smul_add,add_sub_cancel,smul_smul,div_mul_cancel₀ _ b.ne']
  apply p.not_ge
  apply r.largest
  intro f m
  have cl : IsClosed (body X) := isClosed_closure
  rw [← cl.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε z
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr e.le) (sub_lt_self _ d)).mul_const β
  rw [zero_mul] at t
  obtain ⟨n,v⟩ := (t.eventually (gt_mem_nhds z)).exists
  obtain ⟨g,j,k⟩ := outer_iteration r a d e step n m
  exact ⟨g,j,by rw [dist_eq_norm]; exact k.trans_lt v⟩

end
end InfiniteFamilies.Coordinate.SequenceHull
