import InfiniteFamilies.UniformDepth

/-! Gluing a diagonal family of obstructions yields a common approximation depth. -/
namespace InfiniteFamilies.Coordinate.SequenceHull
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections
variable {F : Set (Finset ℕ)} {hf : FullCover F} {P : Partition} {s : Finset ℕ}
variable {f g h : Dual.Star hf} {i j n k : ℕ} {r α c : ℝ}
variable {ε : ℝ}

theorem assemble_bound (p : Independent F P) (d : 0 ≤ r)
    (x : ℕ → Dual.Star hf) (m : ∀ j, ‖x j‖ ≤ r) :
    ∃ f : Dual.Star hf, ‖f‖ ≤ r ∧ ∀ j, agrees (P.D j) f (x j) := by
  rcases d.eq_or_lt with z|b
  · subst r
    refine ⟨0,by simp,fun j => ?_⟩
    rw [norm_le_zero_iff.mp (m j)]
    exact fun _ _ => rfl
  have h (j) : ‖r⁻¹ • x j‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos b,inv_mul_le_iff₀ b,mul_one]
    exact m j
  obtain ⟨y,k,e⟩ := p.assemble hf _ (fun j => local_test _ (h j) _)
  refine ⟨r • y,?_,fun j i hi => ?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos b]
    exact mul_le_of_le_one_right d k
  change r * cf y i = _
  rw [e j i hi]
  change r * (r⁻¹ * cf (x j) i) = _
  rw [mul_inv_cancel_left₀ b.ne']

theorem common_depth (p : Independent F P) (r : Radius hf α) (u : 0 < ε) :
    ∃ n, ∀ f : Dual.Star hf, ‖f‖ ≤ α → ∃ g ∈ stage hf n, ‖f-g‖ < ε := by
  by_contra! h
  choose j d f l b using single_failure p u h r.le_one
  let v : ℕ → ℕ := Nat.rec (j 0 0) fun n k => j (n+1) k
  have a : StrictMono v := strictMono_nat_of_lt_succ fun n => d (n+1) (v n)
  have z (n) : ∃ g : Dual.Star hf, ‖g‖ ≤ α ∧ Bad g (P.D (v n)) n 1 (1-ε/2) := by
    cases n with
    | zero => exact ⟨_,l 0 0,b 0 0⟩
    | succ n => exact ⟨_,l (n+1) (v n),b (n+1) (v n)⟩
  choose g m t using z
  obtain ⟨x,w,e⟩ := assemble_bound p r.nonneg (fun k => g (Function.invFun v k)) (fun _ => m _)
  have c := r.ball (show x ∈ Metric.closedBall (0 : Dual.Star hf) α by
    simpa [Metric.mem_closedBall] using w)
  rw [hull_eq] at c
  obtain ⟨y,i,o⟩ := Metric.mem_closure_iff.mp c (ε/2) (half_pos u)
  obtain ⟨n,k⟩ := Set.mem_iUnion.mp i
  have q := t n y k (x-y) (by
    intro j hj
    rw [one_smul]
    change cf x j - cf y j = cf (g n) j - cf y j
    rw [e (v n) j hj,Function.leftInverse_invFun a.injective])
  rw [dist_eq_norm] at o
  linarith

end
end InfiniteFamilies.Coordinate.SequenceHull
