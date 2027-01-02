import InfiniteFamilies.ColorPacking

/-! Every finite convex combination admits labels where the total value
across the copies is at most the color quota. -/
namespace InfiniteFamilies.Coordinate.ColorStars
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure
variable {n i j k l : ℕ} {s t : Finset ℕ}

abbrev Y (r : ℕ → ℕ) := Dual.Star (cover r)
variable {r : ℕ → ℕ}

def Total (f : Y r) (n : ℕ) (s : Finset ℕ) : ℝ :=
  ∑ i ∈ range (n+1), cf f (code n s i)

def Avoids (f : Y r) : Prop :=
  ∃ m : ℕ, ∀ n, ∃ t : Finset ℕ, t.card ≤ m ∧
    ∀ s ∈ cards n, Disjoint s t → Total f n s ≤ r n

theorem signed_avoids {f : Y r} (a : f ∈ W (cover r)) : Avoids f := by
  refine ⟨1,fun n => ?_⟩
  let T := (levels.D n).filter (fun i => cf f i ≠ 0)
  have h := support a T fun i hi => (mem_filter.mp hi).2
  have m {s : Finset ℕ} (u : s ∈ cards n) {i : ℕ} (b : i < n+1)
      (z : cf f (code n s i) ≠ 0) :
      code n s i ∈ levels.D n ∩ T :=
    mem_inter.mpr ⟨at_level u b,mem_filter.mpr ⟨at_level u b,z⟩⟩
  rcases h n with ⟨v,g⟩|⟨c,cap,g⟩
  · refine ⟨{v},by simp,fun s hs d => ?_⟩
    have e (i) (hi : i ∈ range (n+1)) : cf f (code n s i) = 0 := by
      by_contra b
      have l := g _ (m hs (mem_range.mp hi) b)
      rw [hand_code hs] at l
      exact disjoint_left.mp d l (mem_singleton_self _)
    rw [Total,sum_eq_zero e]
    exact Nat.cast_nonneg _
  refine ⟨∅,by simp,fun s hs _ => ?_⟩
  have z : ‖f‖ ≤ 1 := by simpa [Metric.mem_closedBall] using W_ball _ a
  have l (i) (hi : i ∈ range (n+1)) :
      cf f (code n s i) ≤ if i ∈ c then 1 else 0 := by
    split
    · exact (le_abs_self _).trans ((cf_le f _).trans z)
    next ne =>
      have e : cf f (code n s i) = 0 := by
        by_contra b
        have u := g _ (m hs (mem_range.mp hi) b)
        rw [color_code (mem_range.mp hi)] at u
        exact ne u
      exact e.le
  refine (sum_le_sum l).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have sub : ((range (n+1)).filter fun i => i ∈ c) ⊆ c := fun _ m => (mem_filter.mp m).2
  exact_mod_cast (card_le_card sub).trans cap

theorem convex_avoids (r : ℕ → ℕ) : Convex ℝ {f : Y r | Avoids f} := by
  rintro f ⟨m,h⟩ g ⟨l,e⟩ a b u v eq
  refine ⟨m+l,fun n => ?_⟩
  obtain ⟨s,c,d⟩ := h n
  obtain ⟨t,o,z⟩ := e n
  refine ⟨s ∪ t,(card_union_le _ _).trans (Nat.add_le_add c o),fun r hr dis => ?_⟩
  obtain ⟨dl,dr⟩ := disjoint_union_right.mp dis
  have y : Total (a • f + b • g) n r = a * Total f n r + b * Total g n r := by
    unfold Total
    rw [mul_sum,mul_sum,← sum_add_distrib]
    rfl
  rw [y]
  refine (add_le_add (mul_le_mul_of_nonneg_left (d r hr dl) u)
    (mul_le_mul_of_nonneg_left (z r hr dr) v)).trans_eq ?_
  rw [← add_mul,eq,one_mul]

theorem small_copy {f : Y r} (h : f ∈ convexHull ℝ (W (cover r))) :
    ∃ m, ∀ n ≥ m, ∃ s ∈ cards n, ∃ i < n+1, cf f (code n s i) ≤ (r n:ℝ)/((n:ℝ)+1) := by
  have a : Avoids f := convexHull_min (fun _ z => signed_avoids z) (convex_avoids r) h
  obtain ⟨m,b⟩ := a
  refine ⟨m,fun n hn => ?_⟩
  obtain ⟨t,d,g⟩ := b n
  obtain ⟨s,e,u⟩ := unused (show t.card ≤ n+1 by omega)
  refine ⟨s,e,?_⟩
  by_contra! l
  have y : (∑ _i ∈ range (n+1), (r n:ℝ)/((n:ℝ)+1)) < Total f n s :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega))
      (fun i hi => l i (mem_range.mp hi))
  have z := y.trans_le (g s e u)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    mul_div_cancel₀ _ (by positivity)] at z
  exact (lt_irrefl _ z)

end
end InfiniteFamilies.Coordinate.ColorStars
