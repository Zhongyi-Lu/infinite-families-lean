import InfiniteFamilies.PairEquivalence

/-! Arbitrarily small distortion in the null sequence model with prescribed sequence inradius. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

open ColorStars

theorem levels_live (n : ℕ) : (levels.D n).Nonempty :=
  ⟨_,at_level (hand_valid n 0) (Nat.zero_lt_succ n)⟩

def colorModel (α c : ℝ) (p : 0 < c) (u : c < 1) (n : ℕ) : Model where
  F := family (quota α)
  cover := cover (quota α)
  P := levels
  independent := independent (quota α)
  live := levels_live
  start := n
  c := c
  pos := p
  small := u

theorem late_floor (α c : ℝ) (p : 0 < c) (u : c < 1) :
    ∃ n, FloorBound (colorModel α c p u n) (1+c) := by
  have z : 1 < 1+c := by linarith
  obtain ⟨n,w⟩ := eventually_atTop.1 ((frac_limit (1+c)).eventually (lt_mem_nhds z))
  obtain ⟨f,b,d⟩ := (independent (quota α)).assemble (cover (quota α)) _
    (local_average (quota α))
  refine ⟨n,⟨by linarith, f,b,?_⟩⟩
  intro i m
  change 1 ≤ (1+c) * cf f i
  rw [d _ _ (in_slot levels i),fraction_eq]
  exact (w _ m).le

theorem model_exists (α η : ℝ) (l : 0 ≤ α) (u : α ≤ 1) (e : 0 < η) :
    ∃ S : Model, CompleteSpace (X S) ∧ TopologicalSpace.SeparableSpace (X S) ∧
      NearCZero (X S) η ∧ (atoms (X S)).Countable ∧ Profile (X S) α := by
  let c := min (1/2:ℝ) (η/4)
  have p : 0 < c := lt_min (by norm_num) (by positivity)
  have h : c ≤ 1/2 := min_le_left _ _
  have q : c < 1 := by linarith
  have w : c ≤ η/4 := min_le_right _ _
  have d : (1+c)*(1+c) < 1+η := by nlinarith
  obtain ⟨n,f⟩ := late_floor α c p q
  let S := colorModel α c p q n
  have a : Radius S.cover α := quota_radius α l u
  exact ⟨S,complete f,separable S,distortion f d,countable_atoms S,ordered_profile a⟩

end
end InfiniteFamilies.Coordinate.OrderedPairs
