import InfiniteFamilies.DyadicSlices
import InfiniteFamilies.ExhaustiveDiagonal

namespace InfiniteFamilies.Coordinate
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Crossing
open Density
variable {F : Set (Finset ℕ)} {w : ℕ → ℝ} {A : Set ℕ}

theorem nonpathological_analytic {I : Set (Set ℕ)}
    (h : NonpathologicalP I) (p : Set.univ ∉ I) : AnalyticPIdeal I := by
  obtain ⟨W,pt,eq⟩ := (nonpathologicalP_iff I).mp h
  exact analyticP_of_exh (φ := rowCode pt) (fun A => (eq A).trans (exh_rowCode pt A).symm) p

theorem density_proper : ¬ ZeroDensity Set.univ := by
  intro h
  obtain ⟨N,b⟩ := block_exh.mpr h (1/2) (by norm_num)
  have le := b (dyadic N) (Set.subset_univ _) (fun _ hi => (large_index hi).le)
    _ ⟨N,rfl⟩
  rw [block_mass,inter_self,dyadic_card] at le
  push_cast at le
  rw [div_self (by positivity)] at le
  norm_num at le

theorem crossing_eq (w : ℕ → ℝ) :
    intersection w = {A | ZeroDensity A} ∩ series w :=
  Set.ext fun A => and_congr_right fun _ => single_series w A

end Crossing

end
end InfiniteFamilies.Coordinate
