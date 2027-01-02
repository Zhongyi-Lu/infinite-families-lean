import InfiniteFamilies.PairHalfSharp

/-! Realize the sharp attainment threshold and the relative continuity transition for every sequence inradius. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

open ColorStars

theorem color_spare (α c : ℝ) (p : 0 < c) (u : c < 1) (m : ℕ) :
    Spare (colorModel α c p u m) := by
  intro n l i d
  change i ∈ levels.D n at d
  have f := hand_valid n i
  have e : ∃ j ∈ levels.D n, j ≠ i ∧ hand n j = hand n i := by
    by_cases h : ColorStars.code n (hand n i) 0 = i
    · have a : 1 < n+1 := by omega
      refine ⟨_,at_level f a,?_,hand_code f 1⟩
      intro k
      have z := congrArg (color 2) (k.trans h.symm)
      rw [color_code (by decide : 1 < 2),color_code (by decide : 0 < 2)] at z
      omega
    exact ⟨_,at_level f (Nat.zero_lt_succ n),h,hand_code f 0⟩
  obtain ⟨j,g,v,b⟩ := e
  obtain ⟨w,t⟩ := card_pos.mp (show 0 < (hand n i).card by
    rw [(mem_powersetCard.mp f).2]
    exact width_pos n)
  refine ⟨j,g,v,?_⟩
  change ({i,j} : Finset ℕ) ∈ family (quota α)
  apply star_mem (insert_subset d (singleton_subset_iff.mpr g)) (v := w)
  intro k a
  simp only [mem_insert,mem_singleton] at a
  rcases a with rfl|rfl
  · exact t
  exact b.symm ▸ t

def SharpHalf (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  (∀ x : V, 1/2 < coefficient x → Admits x (coefficient x)) ∧
  (∀ ε : ℝ, 0 < ε → ∃ x : V, ‖x‖ < ε ∧ coefficient x = 1/2 ∧ ¬ Admits x (1/2)) ∧
  ContinuousOn (fun x : V => max (coefficient x) (1/2)) (Metric.closedBall 0 1)

theorem threshold_spectrum (α η : ℝ) (l : 0 ≤ α) (u : α ≤ 1) (e : 0 < η) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V),
      CompleteSpace V ∧ TopologicalSpace.SeparableSpace V ∧ NearCZero V η ∧
      Polyhedral V ∧ (atoms V).Countable ∧ Profile V α ∧
      FiniteEvaluations V ∧ RadialSegment V ∧ SharpHalf V := by
  let c := min (1/2:ℝ) (η/4)
  have p : 0 < c := lt_min (by norm_num) (by positivity)
  have h : c ≤ 1/2 := min_le_left _ _
  have q : c < 1 := by linarith
  have w : c ≤ η/4 := min_le_right _ _
  have d : (1+c)*(1+c) < 1+η := by nlinarith
  obtain ⟨n,f⟩ := late_floor α c p q
  let S := colorModel α c p q n
  have a : Radius S.cover α := quota_radius α l u
  have v : Spare S := color_spare α c p q n
  exact ⟨X S,inferInstance,inferInstance,complete f,separable S,distortion f d,
    polyhedral S,countable_atoms S,ordered_profile a,finite_evaluations S,
    segment_exists S,⟨fun _ => attained_above_half,fun _ => half_sharp v,clipped S⟩⟩

end
end InfiniteFamilies.Coordinate.OrderedPairs
