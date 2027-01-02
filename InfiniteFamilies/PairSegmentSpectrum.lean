import InfiniteFamilies.PairRadial

/-! Prescribe the sequence-space radius while retaining a full segment of exact coefficients, radial limits and interior non-attainment. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

def RadialSegment (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  ∃ (v e : V) (b : ℝ), 0 < b ∧ e ∈ atoms V ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      let x := t • e + (1-t) • v
      ‖x‖ = 1 ∧ coefficient x = t ∧
      (t < 1 → ¬ ExtremeSeries x) ∧
      Tendsto (fun r : ℝ => coefficient (r • x)) (𝓝[<] 1) (𝓝 (max t ((1-t)/2))) ∧
      (0 < t → t < 1/3 → ∀ᶠ r : ℝ in 𝓝[<] 1,
        let a := (1+b-r*(1+t*b))/(2*b)
        coefficient (r • x) = a ∧ 0 < a ∧ ¬ Admits (r • x) a)

theorem segment_exists (S : Model) : RadialSegment (X S) := by
  obtain ⟨D⟩ := track_exists S
  exact ⟨D.v,D.tip,D.db,wp S D.j,D.atom,fun _ p q =>
    ⟨D.sphere p q,D.exact_point p q,D.no_series p,D.radial p q,D.unattained⟩⟩

theorem segment_spectrum (α η : ℝ) (l : 0 ≤ α) (u : α ≤ 1) (e : 0 < η) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V),
      CompleteSpace V ∧ TopologicalSpace.SeparableSpace V ∧ NearCZero V η ∧
      Polyhedral V ∧ (atoms V).Countable ∧ Profile V α ∧ RadialSegment V := by
  obtain ⟨S,c,s,d,a,b⟩ := model_exists α η l u e
  exact ⟨X S,inferInstance,inferInstance,c,s,d,polyhedral S,a,b,segment_exists S⟩

end
end InfiniteFamilies.Coordinate.OrderedPairs
