import InfiniteFamilies.PoolSelection

/-! For a nonnegative nonincreasing weight, crossing the series condition
with density zero is representable exactly when one condition implies the other. -/

namespace InfiniteFamilies.Coordinate
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Crossing
open Density
variable {F : Set (Finset ℕ)} {w : ℕ → ℝ} {A : Set ℕ}

theorem condensed_criterion (h : Antitone w) (nn : ∀ x, 0 ≤ w x) :
    PositiveLowerBound (condensed w) ↔ PositiveLowerBound (fun n => n * w n) := by
  constructor
  · rintro ⟨c,pc,N,bd⟩
    refine ⟨c/2,half_pos pc,2^N,fun x hx => ?_⟩
    let j := Nat.log 2 x
    have le : N ≤ j := Nat.le_log_of_pow_le (by decide) hx
    have lo : (2:ℝ)^j ≤ x := by
      exact_mod_cast Nat.pow_log_le_self 2 (show x ≠ 0 from
        ne_of_gt ((by positivity : 0 < (2:ℕ)^N).trans_le hx))
    have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
    have a := bd (j+1) (by omega)
    unfold condensed at a
    rw [pow_succ] at a
    have b : (2:ℝ)^j * w (2^(j+1)) ≤ x * w x :=
      mul_le_mul lo (h hi.le) (nn _) (by positivity)
    linarith
  rintro ⟨c,pc,N,bd⟩
  refine ⟨c,pc,N,fun j hj => ?_⟩
  simpa [condensed] using bd (2^j) (hj.trans Nat.lt_two_pow_self.le)

theorem density_of_floor (nn : ∀ x, 0 ≤ w x) (h : Antitone w)
    (floor : PositiveLowerBound (condensed w)) : series w ⊆ {A | ZeroDensity A} := by
  obtain ⟨c,pc,N,bd⟩ := floor
  intro A ha
  apply Density.small_zero
  intro ε pe
  obtain ⟨M,b⟩ := (single_series _ _).mpr ha (c/2*ε) (by positivity)
  refine ⟨max M N,?_⟩
  intro j hj v hv
  let t := (dyadic j).filter (· ∈ A)
  have sub : t ⊆ dyadic j := filter_subset _ _
  have a := b t (fun _ hx => (mem_filter.mp hx).2)
    (fun _ hx => (le_max_left _ _).trans (hj.trans (large_index (sub hx)).le))
    _ (Set.mem_singleton _)
  have bound := (dyadic_bounds h nn sub).1.trans a
  have d := bd (j+1) (by omega)
  rw [show v = (fun _ => (2^j : ℝ)⁻¹) from Set.mem_singleton_iff.mp hv,
    mass,sum_const,nsmul_eq_mul,abs_of_pos (by positivity),← div_eq_mul_inv]
  apply le_of_mul_le_mul_left _ (half_pos pc)
  exact (mul_le_mul_of_nonneg_right (by linarith : c/2 ≤ condensed w (j+1)/2)
    (by positivity)).trans bound

theorem floor_of_rep (nn : ∀ x, 0 ≤ w x) (h : Antitone w)
    (div : ¬ Summable w) (rep : ByNoCopy ({A | ZeroDensity A} ∩ series w)) :
    PositiveLowerBound (condensed w) := by
  rw [← crossing_eq] at rep
  obtain ⟨F,hf,eq⟩ := rep
  by_contra low
  have repr (A) := (system_iff w A).trans (eq A)
  obtain ⟨δ,pd,N,a⟩ := uniform_detection hf (system_pt w) repr
    (by norm_num : (0:ℝ) < 1/16)
  obtain ⟨s,late,big,tiny⟩ := pools_evade h nn div low hf (fun A b => ((eq A).mpr b).1) pd N
  have small := a s late tiny w (Set.mem_insert _ _)
  linarith

theorem crossing_iff_inclusion (nn : ∀ x, 0 ≤ w x) (h : Antitone w)
    (div : ¬ Summable w) :
    ByNoCopy ({A | ZeroDensity A} ∩ series w) ↔ series w ⊆ {A | ZeroDensity A} := by
  refine ⟨fun rep => density_of_floor nn h (floor_of_rep nn h div rep),fun sub => ?_⟩
  rw [Set.inter_eq_self_of_subset_right sub]
  exact series_rep _

theorem crossing_iff_lower_bound (nn : ∀ x, 0 ≤ w x) (h : Antitone w)
    (div : ¬ Summable w) :
    ByNoCopy ({A | ZeroDensity A} ∩ series w) ↔
      ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, c ≤ (n:ℝ) * w n := by
  rw [← show PositiveLowerBound (condensed w) ↔
      ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, c ≤ (n:ℝ) * w n from condensed_criterion h nn]
  exact ⟨floor_of_rep nn h div, fun b =>
    (crossing_iff_inclusion nn h div).mpr (density_of_floor nn h b)⟩

theorem crossing_iff_comparable (nn : ∀ x, 0 ≤ w x) (h : Antitone w) :
    ByNoCopy ({A | ZeroDensity A} ∩ series w) ↔
      (series w ⊆ {A | ZeroDensity A} ∨ {A | ZeroDensity A} ⊆ series w) := by
  constructor
  · intro rep
    by_cases fin : Summable w
    · right
      intro A _
      exact fin.abs.indicator _
    exact Or.inl ((crossing_iff_inclusion nn h fin).mp rep)
  rintro (sub|sub)
  · rw [Set.inter_eq_self_of_subset_right sub]
    exact series_rep _
  rw [Set.inter_eq_self_of_subset_left sub]
  exact zero_ideal

end Crossing
end
end InfiniteFamilies.Coordinate
