import InfiniteFamilies.BanachCopy
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Elementary parallelogram obstructions for embeddings of real ℓ¹ into a Hilbert space. Only finitely supported signs are used. -/
namespace InfiniteFamilies.Coordinate.HilbertObstruction
open Finset Filter Topology
open scoped Classical ZeroAtInfty lp RealInnerProductSpace
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def HilbertFree (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] :=
  ∀ (T : E →L[ℝ] H) (C : ℝ), 0 < C → ¬ ∀ x, ‖x‖ ≤ C * ‖T x‖

def atom (n : ℕ) : ℓ¹(ℕ,ℝ) := lp.single 1 n 1

theorem atom_norm (n : ℕ) : ‖atom n‖ = 1 := by
  rw [atom,lp.norm_single (by norm_num : 0 < (1 : ENNReal))]
  simp

def Signs (n : ℕ) (x : ℕ → ℝ) := ∀ i, |x i| = if i < n then 1 else 0

theorem sign_step {n : ℕ} {x y : ℕ → ℝ} (h : Signs n x)
    (a : ∀ i, y i = if i = n then 1 else 0) :
    Signs (n+1) (x+y) ∧ Signs (n+1) (x-y) := by
  have step (i) : |x i + y i| = (if i < n+1 then 1 else 0) ∧
      |x i - y i| = if i < n+1 then 1 else 0 := by
    by_cases eq : i = n
    · subst i
      have z : x n = 0 := abs_eq_zero.mp (by simpa using h n)
      simp [a,z]
    have e : i < n+1 ↔ i < n := by omega
    simp [a,eq,h i,e]
  exact ⟨fun i => (step i).1,fun i => (step i).2⟩

theorem one_min (T : ℓ¹(ℕ,ℝ) →L[ℝ] H) (n : ℕ) :
    ∃ x : ℓ¹(ℕ,ℝ), Signs n x ∧ ‖T x‖^2 ≤ (n:ℝ) * ‖T‖^2 := by
  induction n with
  | zero => exact ⟨0,by intro; simp,by simp⟩
  | succ n ih =>
    obtain ⟨x,hx,b⟩ := ih
    have a (i) : atom n i = if i = n then 1 else 0 := by simp [atom,lp.single_apply,Pi.single_apply]
    obtain ⟨p,m⟩ := sign_step hx a
    have l := T.le_opNorm (atom n)
    rw [atom_norm,mul_one] at l
    have le := pow_le_pow_left₀ (norm_nonneg _) l 2
    have eq := parallelogram_law_with_norm ℝ (T x) (T (atom n))
    by_cases c : ‖T x + T (atom n)‖^2 ≤ (n+1:ℕ) * ‖T‖^2
    · exact ⟨x+atom n,p,by rw [map_add];exact c⟩
    refine ⟨x-atom n,m,?_⟩
    rw [map_sub]
    push_cast at c ⊢
    linarith

theorem one_free : HilbertFree ℓ¹(ℕ,ℝ) H := by
  intro T C p low
  obtain ⟨n,h⟩ := exists_nat_gt (C^2 * ‖T‖^2)
  obtain ⟨x,hx,le⟩ := one_min T n
  have s : HasSum (fun i => |x i|) ‖x‖ := by
    simpa [Real.norm_eq_abs] using lp.hasSum_norm (by simp) x
  have b : (n:ℝ) ≤ ‖x‖ := by
    have v := (s.summable.sum_le_tsum (range n) (fun i _ => abs_nonneg _)).trans_eq s.tsum_eq
    have e : ∑ i ∈ range n, |x i| = ∑ _i ∈ range n, (1:ℝ) :=
      sum_congr rfl fun i hi => by rw [hx i,ite_eq_left (mem_range.mp hi)]
    simpa [e] using v
  have hi := pow_le_pow_left₀ (Nat.cast_nonneg n) (b.trans (low x)) 2
  rw [mul_pow] at hi
  have z := hi.trans (mul_le_mul_of_nonneg_left le (sq_nonneg C))
  have pos : 0 < (n:ℝ) := (by positivity : 0 ≤ C^2 * ‖T‖^2).trans_lt h
  nlinarith [mul_lt_mul_of_pos_right h pos]

end
end InfiniteFamilies.Coordinate.HilbertObstruction
