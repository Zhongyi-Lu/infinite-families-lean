import InfiniteFamilies.MidpointFaces

/-! Binary averages in a real normed space. -/
namespace InfiniteFamilies.Coordinate.Sections
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {S : Set X}

def halfSum (x y : X) := (1/2:ℝ) • x + (1/2:ℝ) • y

theorem binary_step {x y : X} {a b : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) (e : a+b=1) :
    ∃ z ∈ ({x,y} : Set X), ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v=1 ∧
      a • x + b • y = halfSum z (u • x + v • y) := by
  by_cases d : 1 ≤ 2*a
  · refine ⟨x,by simp,2*a-1,2*b,by linarith,by linarith,by linarith,?_⟩
    unfold halfSum
    module
  refine ⟨y,by simp,2*a,2*b-1,by linarith,by linarith,by linarith,?_⟩
  unfold halfSum
  module

theorem binary_approx (m : ∀ x ∈ S, ∀ y ∈ S, halfSum x y ∈ S)
    {x y : X} (p : x ∈ S) (q : y ∈ S) {a b : ℝ} (u : 0 ≤ a) (v : 0 ≤ b)
    (e : a+b=1) (n : ℕ) : ∃ z ∈ S, ‖a • x + b • y - z‖ ≤ (1/2:ℝ)^n * ‖y-x‖ := by
  induction n generalizing a b with
  | zero =>
    refine ⟨x,p,?_⟩
    have eq : a • x + b • y - x = b • (y-x) := by
      rw [show a = 1-b by linarith]
      module
    rw [eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg v,pow_zero,one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  | succ n ih =>
    obtain ⟨z,h,r,t,l,w,c,d⟩ := binary_step (x := x) (y := y) u v e
    obtain ⟨g,i,j⟩ := ih l w c
    have k : z ∈ S := by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
      rcases h with rfl|rfl <;> assumption
    refine ⟨_,m z k g i,?_⟩
    rw [d,halfSum,halfSum,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ) < 1/2),pow_succ']
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left j (by norm_num)

theorem convex_closure (m : ∀ x ∈ S, ∀ y ∈ S, halfSum x y ∈ S) :
    Convex ℝ (closure S) := by
  have k : ∀ x ∈ closure S, ∀ y ∈ closure S, halfSum x y ∈ closure S := by
    intro x hx y hy
    have c : Continuous (fun p : X × X => halfSum p.1 p.2) :=
      (continuous_fst.const_smul _).add (continuous_snd.const_smul _)
    have d : (x,y) ∈ closure (S ×ˢ S) := by rw [closure_prod_eq]; exact ⟨hx,hy⟩
    exact (closure_minimal (s := S ×ˢ S) (t := (fun p : X × X => halfSum p.1 p.2) ⁻¹' closure S)
      (fun p h => subset_closure (m _ h.1 _ h.2)) (isClosed_closure.preimage c)) d
  intro x hx y hy a b u v e
  rw [← closure_closure (s := S)]
  apply Metric.mem_closure_iff.mpr
  intro ε h
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const ‖y-x‖
  rw [zero_mul] at t
  obtain ⟨n,l⟩ := (t.eventually (gt_mem_nhds h)).exists
  obtain ⟨z,i,r⟩ := binary_approx k hx hy u v e n
  exact ⟨z,i,by rw [dist_eq_norm]; exact r.trans_lt l⟩

end
end InfiniteFamilies.Coordinate.Sections
