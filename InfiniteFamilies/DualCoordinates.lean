import InfiniteFamilies.CombinatorialDual

/-! Finite absolute sums test the full dual of a hereditary cover. -/
namespace InfiniteFamilies.Coordinate.Boundary
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {F : Set (Finset ℕ)} {hf : FullCover F} {s t : Finset ℕ} {i j n : ℕ}

def unit (hf : FullCover F) (i : ℕ) : Dual.X hf := Dual.realize hf (Dual.basis i)
def cf (f : Dual.Star hf) (i : ℕ) := f (unit hf i)

theorem unit_val (hf : FullCover F) (i j) :
    (unit hf i).val j = if i = j then 1 else 0 := by
  change Dual.basis i j = _
  simp [Dual.basis,Finsupp.single_apply,eq_comm]

theorem unit_le (hf : FullCover F) (i) : ‖unit hf i‖ ≤ 1 := by
  rw [Space.norm_le_iff]
  intro s _
  by_cases h : i ∈ s <;> simp [mass,unit_val,apply_ite abs,h]

theorem cf_le (f : Dual.Star hf) (i) : |cf f i| ≤ ‖f‖ := by
  rw [cf,← Real.norm_eq_abs]
  exact (f.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (unit_le _ _))

def orient (r : ℝ) : ℝ := if 0 ≤ r then 1 else -1

theorem abs_orient (r) : |orient r| = 1 := by unfold orient; split <;> simp

theorem orient_mul (r) : orient r * r = |r| := by
  unfold orient
  split
  · next h => simp [abs_of_nonneg h]
  · next h => simp [abs_of_neg (not_le.mp h)]

theorem mul_abs (r) : orient r * |r| = r := by
  unfold orient
  split
  · next h => simp [abs_of_nonneg h]
  · next h => simp [abs_of_neg (not_le.mp h)]

def vec (hf : FullCover F) (s : Finset ℕ) (a : ℕ → ℝ) : Dual.X hf :=
  ∑ i ∈ s, a i • unit hf i

theorem vec_val (hf : FullCover F) (s a i) :
    (vec hf s a).val i = if i ∈ s then a i else 0 := by
  have h : vec hf s a = Dual.realize hf (∑ j ∈ s, a j • Dual.basis j) := by
    simp [vec,unit]
  rw [h]
  change (∑ j ∈ s, a j • Dual.basis j) i = _
  simp [Dual.basis,Finsupp.single_apply]

theorem eval_vec (f : Dual.Star hf) (s a) :
    f (vec hf s a) = ∑ i ∈ s, a i * cf f i := by simp [vec,cf]

def Control (hf : FullCover F) (a : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ x : Dual.X hf, ∀ s : Finset ℕ, (∑ i ∈ s, |x.val i| * |a i|) ≤ C * ‖x‖

theorem control (f : Dual.Star hf) : Control hf (cf f) ‖f‖ := by
  intro x s
  let a := fun i => |x.val i| * orient (cf f i)
  have u : ‖vec hf s a‖ ≤ ‖x‖ := by
    rw [Space.norm_le_iff]
    intro t ht
    refine (sum_le_sum fun i _ => ?_).trans (x.below _ ht)
    rw [vec_val]
    split <;> simp [a,abs_mul,abs_orient]
  have g := (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans
    ((f.le_opNorm (vec hf s a)).trans (mul_le_mul_of_nonneg_left u (norm_nonneg _))))
  simpa only [eval_vec,a,mul_assoc,orient_mul] using g

theorem trunc_val (f : Dual.Star hf) (x : Dual.X hf) (s) :
    f (x.trunc s) = ∑ i ∈ s, x.val i * cf f i := by
  rw [← eval_vec]
  apply congrArg f
  apply Space.ext
  intro i
  rw [vec_val]
  by_cases h : i ∈ s <;> simp [Space.trunc,Space.val,Space.make,h]

theorem op_le {f : Dual.Star hf} {C : ℝ} (p : 0 ≤ C) (a : Control hf (cf f) C) :
    ‖f‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound f p
  intro x
  apply le_of_tendsto (f.continuous.continuousAt.tendsto.comp x.tendsto_trunc).norm
  refine Eventually.of_forall fun s => ?_
  change ‖f (x.trunc s)‖ ≤ _
  rw [Real.norm_eq_abs,trunc_val]
  exact (abs_sum_le_sum_abs _ _).trans (by simpa only [abs_mul] using a x s)

end
end InfiniteFamilies.Coordinate.Boundary
