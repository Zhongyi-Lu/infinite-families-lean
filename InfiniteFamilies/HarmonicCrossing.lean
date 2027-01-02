import InfiniteFamilies.MonotoneIntersection
import InfiniteFamilies.SingleWeightFailure

/-! A second explicit counterexample. Each dyadic block has harmonic mass. -/

namespace InfiniteFamilies.Coordinate
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Crossing
open Density
variable {F : Set (Finset ℕ)} {w : ℕ → ℝ} {A : Set ℕ}

open Packets

def harmonicBlock (x : ℕ) : ℝ :=
  1 / ((2:ℝ)^(Nat.log 2 x) * ((Nat.log 2 x:ℝ) + 1))

theorem harmonic_pos (x : ℕ) : 0 < harmonicBlock x := by unfold harmonicBlock; positivity

theorem harmonic_anti : Antitone harmonicBlock := by
  intro i j h
  unfold harmonicBlock
  have a := Nat.log_mono_right (b := 2) h
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul (pow_le_pow_right₀ (by norm_num) a)
      (add_le_add_left (Nat.cast_le.mpr a) _) (by positivity) (by positivity))

theorem harmonic_condensed (j : ℕ) : condensed harmonicBlock j = 1 / ((j:ℝ)+1) := by
  rw [condensed,harmonicBlock,Nat.log_pow (by decide : 1 < 2)]
  field_simp

theorem harmonic_diverges : ¬ Summable harmonicBlock := by
  intro fin
  have s : Summable (condensed harmonicBlock) :=
    (summable_condensed_iff_of_nonneg (fun i => (harmonic_pos i).le)
      (fun _ _ _ h => harmonic_anti h)).mpr fin
  apply Real.not_summable_one_div_natCast
  rw [← summable_nat_add_iff 1]
  exact s.congr fun j => by simp [harmonic_condensed]

theorem harmonic_not_representable : ¬ ByNoCopy ({A | ZeroDensity A} ∩ series harmonicBlock) := by
  intro rep
  obtain ⟨c,p,N,h⟩ := floor_of_rep (fun i => (harmonic_pos i).le) harmonic_anti
    harmonic_diverges rep
  obtain ⟨k,gt⟩ := exists_nat_gt (1/c)
  have a := h (k+N) (by omega)
  rw [harmonic_condensed,le_div_iff₀ (by positivity)] at a
  push_cast at a
  nlinarith [(div_lt_iff₀ p).mp gt]

theorem harmonic_counterexample :
    ByNoCopy {A | ZeroDensity A} ∧ ByNoCopy (series harmonicBlock) ∧
    AnalyticPIdeal ({A | ZeroDensity A} ∩ series harmonicBlock) ∧
    NonpathologicalP ({A | ZeroDensity A} ∩ series harmonicBlock) ∧
    ¬ ByNoCopy ({A | ZeroDensity A} ∩ series harmonicBlock) ∧
    ¬ SingleWeight ({A | ZeroDensity A} ∩ series harmonicBlock) := by
  have np := nonpathological harmonicBlock
  rw [crossing_eq] at np
  exact ⟨zero_ideal,series_rep _,nonpathological_analytic np (fun h => density_proper h.1),
    np,harmonic_not_representable,fun h => harmonic_not_representable h.represent⟩

end Crossing

/-- Negative answer to Problem 4.3 in arXiv:1905.13484v1. -/
theorem problem_4_3 :
    ∃ I : Set (Set ℕ), AnalyticPIdeal I ∧ NonpathologicalP I ∧ ¬ Packets.SingleWeight I := by
  obtain ⟨_, _, analytic, np, _, failure⟩ := Crossing.harmonic_counterexample
  exact ⟨_, analytic, np, failure⟩

end
end InfiniteFamilies.Coordinate
