import InfiniteFamilies.PairNormers
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Uniform tail estimates on finite-dimensional spaces, also after removing a common initial segment. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

theorem uniform_small (L : Submodule ℝ (Y S)) [FiniteDimensional ℝ L]
    (v : ∀ y ∈ L, Tendsto (fun i => part S i y) atTop (𝓝 0)) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ y ∈ L, ‖part S i y‖ ≤ ‖y‖/4 := by
  have h : IsCompact (Metric.sphere (0 : L) 1) := isCompact_sphere _ _
  obtain ⟨T,_,d,b⟩ := h.finite_cover_balls (by norm_num : (0:ℝ)<1/8)
  have a (y : L) : ∀ᶠ i in atTop, ‖part S i y.val‖ < 1/8 :=
    (v _ y.property).norm.eventually (gt_mem_nhds (by norm_num : ‖(0:Y S)‖ < 1/8))
  obtain ⟨N,w⟩ := eventually_atTop.1 ((eventually_all_finite d).mpr (fun y _ => a y))
  refine ⟨N,fun i l y u => ?_⟩
  by_cases e : y = 0
  · simp [e]
  let z : L := ⟨‖y‖⁻¹ • y,L.smul_mem _ u⟩
  have q : z ∈ Metric.sphere 0 1 := by
    change dist z.val (0 : Y S) = 1
    rw [dist_zero_right]
    exact norm_smul_inv_norm e
  obtain ⟨t,g,p⟩ := Set.mem_iUnion₂.mp (b q)
  have r : ‖z.val - t.val‖ < 1/8 := by
    change dist z.val t.val < 1/8 at p
    rw [dist_eq_norm] at p
    exact p
  have c := (part_le i _).trans_lt r
  rw [map_sub] at c
  have m : ‖part S i z.val‖ ≤ 1/4 := by
    linarith [norm_le_norm_sub_add (part S i z.val) (part S i t.val), w i l t g]
  change ‖part S i (‖y‖⁻¹ • y)‖ ≤ _ at m
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg _),
    inv_mul_le_iff₀ (norm_pos_iff.mpr e)] at m
  linarith

def tailMap (S : Model) (n : ℕ) : X S →ₗ[ℝ] Y S :=
  view S - (mask S.cover (front S.P n)).comp (view S)

theorem tail_part (x : X S) (n i : ℕ) :
    part S i (tailMap S n x) = if i < n then 0 else block S i x := by
  have m (k) (h : k ∈ S.P.D i) :
      cf (tailMap S n x) k = if i < n then 0 else cf (view S x) k := by
    change cf (view S x) k - cf (mask S.cover (front S.P n) (view S x)) k = _
    rw [cf_mask]
    by_cases t : i < n <;> simp [cut,front_mem h,t]
  split_ifs with t
  · rw [← (part S i).map_zero]
    exact part_eq.mpr fun k h => (m k h).trans (ite_eq_left t)
  exact part_eq.mpr fun k h => (m k h).trans (ite_eq_right t)

theorem tail_uniform (L : Submodule ℝ (X S)) [FiniteDimensional ℝ L] (n : ℕ) :
    ∃ M : ℕ, ∀ i ≥ M, ∀ x ∈ L, ‖part S i (tailMap S n x)‖ ≤ ‖tailMap S n x‖/4 := by
  let U := L.map (tailMap S n)
  have d : ∀ y ∈ U, Tendsto (fun i => part S i y) atTop (𝓝 0) := by
    rintro _ ⟨x,_,rfl⟩
    apply (vanishes x).congr'
    filter_upwards [eventually_ge_atTop n] with i hi
    rw [tail_part,ite_eq_right (not_lt.mpr hi)]
  obtain ⟨M,h⟩ := uniform_small U d
  exact ⟨M,fun i l x b => h i l _ ⟨x,b,rfl⟩⟩

theorem finite_tail (L : Submodule ℝ (X S)) [FiniteDimensional ℝ L] (n : ℕ) :
    ∃ M > n, ∀ x ∈ L, ∀ j ≥ M, ∃ k, n ≤ k ∧ k < M ∧ ‖block S j x‖ ≤ ‖block S k x‖ := by
  obtain ⟨m,u⟩ := tail_uniform L n
  let M := max m (n+1)
  have l : n < M := lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right _ _)
  refine ⟨M,l,fun x b j d => ?_⟩
  let y := tailMap S n x
  have a (i) (h : M ≤ i) : ‖part S i y‖ ≤ ‖y‖/4 :=
    u _ (le_trans (le_max_left _ _) h) x b
  have r : ‖block S j x‖ ≤ ‖y‖/4 := by
    simpa only [y,tail_part,ite_eq_right (not_lt.mpr (l.le.trans d))] using a j d
  by_contra! h
  have z : ‖y‖ ≤ ‖y‖/4 := by
    apply of_parts (by positivity)
    intro i
    rcases lt_or_ge i M with t|t
    · change ‖part S i (tailMap S n x)‖ ≤ _
      rw [tail_part]
      split_ifs with e
      · rw [norm_zero]; positivity
      exact (h i (not_lt.mp e) t).le.trans r
    exact a i t
  linarith [h n le_rfl l,norm_nonneg (block S n x)]

theorem initial_bound (L : Submodule ℝ (X S)) [FiniteDimensional ℝ L] :
    ∃ N : ℕ, ∀ i ≥ N, ∀ x ∈ L, ‖block S i x‖ ≤ ‖x‖/2 := by
  let U := L.map (view S)
  have d : ∀ y ∈ U, Tendsto (fun i => part S i y) atTop (𝓝 0) := by
    rintro _ ⟨x,_,rfl⟩
    exact vanishes x
  obtain ⟨N,h⟩ := uniform_small U d
  refine ⟨N,fun i b x m => ?_⟩
  have a : ‖block S i x‖ ≤ ‖view S x‖/4 := h _ b _ ⟨x,m,rfl⟩
  nlinarith [view_bound x,mul_le_mul_of_nonneg_left S.small.le (norm_nonneg x)]

theorem finite_pairs (L : Submodule ℝ (X S)) [FiniteDimensional ℝ L] :
    ∃ M : ℕ, ∀ x ∈ L, ‖x‖ ≤ 1 ↔
      ∀ i j, i < j → j < M →
        ‖block S i x‖ + weight S i * ‖block S j x‖ ≤ 1 + weight S i := by
  obtain ⟨N,u⟩ := initial_bound L
  obtain ⟨M,_,b⟩ := finite_tail L N
  refine ⟨M,fun x m => ⟨fun h _ _ p _ => pair_bound h p,fun h => ?_⟩⟩
  have d : ‖x‖ ≤ max 1 (‖x‖/2) := by
    rw [norm_pair]
    intro i j p
    by_cases l : N ≤ i
    · have w := mul_le_mul_of_nonneg_left (u j (l.trans p.le) x m) (wp S i).le
      have a := mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) (‖x‖/2))
        (add_pos zero_lt_one (wp S i)).le
      linarith [u i l x m]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) (‖x‖/2))
      (add_pos zero_lt_one (wp S i)).le)
    rw [one_mul]
    rcases lt_or_ge j M with y|y
    · exact h i j p y
    obtain ⟨k,v,t,g⟩ := b x m j y
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left g (wp S i).le))
      (h _ _ (lt_of_lt_of_le (lt_of_not_ge l) v) t)
  rcases le_max_iff.mp d with t|t <;> linarith

end
end InfiniteFamilies.Coordinate.OrderedPairs
