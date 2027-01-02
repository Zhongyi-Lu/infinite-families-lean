import InfiniteFamilies.PairJoint

/-! At a fixed ball point every inactive ordered functional has a uniform positive gap. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def GapAt (T : Set (V →ₗ[ℝ] ℝ)) (x : V) :=
  ∃ r : ℝ, r < 1 ∧ ∀ f ∈ T, f x < 1 → f x ≤ r

def DualGap (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  ∀ x : V, ‖x‖ = 1 → ∃ r : ℝ, r < 1 ∧
    ∀ f ∈ atoms (V →L[ℝ] ℝ), f x ≠ 1 → f x ≤ r

theorem row_gap {x : X S} (h : ‖x‖ ≤ 1) (i : ℕ) (f : Y S →L[ℝ] ℝ) (b : ‖f‖ ≤ 1)
    (T : ℕ → Set (Y S →L[ℝ] ℝ)) (d : ∀ j, (T j).Finite)
    (m : ∀ j, ∀ g ∈ T j, ‖g‖ ≤ 1) :
    ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ j, i < j → ∀ g ∈ T j, functional S i j f g x < 1 →
      functional S i j f g x ≤ r := by
  let a := 1+weight S i
  have p : 0 < a := add_pos zero_lt_one (wp S i)
  have u := (upper_eval b (block S i x)).trans (unit_bound h i)
  rcases u.eq_or_lt with y|y
  · refine Eventually.of_forall ?_
    intro r j l g _ w
    have q := pair_bound h l
    have z : block S j x = 0 := by
      apply norm_le_zero_iff.mp
      apply (mul_le_mul_iff_right₀ (wp S i)).mp
      linarith [upper_eval b (block S i x)]
    rw [functional_eq,y,z,map_zero,mul_zero,add_zero,inv_mul_cancel₀ p.ne'] at w
    exact w.false.elim
  let c := a⁻¹ * f (block S i x)
  have g : c < 1 := (inv_mul_lt_iff₀ p).mpr (by rwa [mul_one])
  obtain ⟨s,t,v⟩ := exists_between g
  have L : Tendsto (fun j => a⁻¹ * (f (block S i x) + weight S i * ‖block S j x‖))
      atTop (𝓝 c) := by
    simpa only [norm_zero,mul_zero,add_zero,c] using
      (((vanishes x).norm.const_mul (weight S i)).const_add (f (block S i x))).const_mul a⁻¹
  obtain ⟨N,w⟩ := eventually_atTop.1 (L.eventually (gt_mem_nhds t))
  have B (j) (g : Y S →L[ℝ] ℝ) : ∀ᶠ r : ℝ in 𝓝[<] 1,
      functional S i j f g x < 1 → functional S i j f g x ≤ r := by
    by_cases k : functional S i j f g x < 1
    · exact (eventually_nhdsWithin_of_eventually_nhds (le_mem_nhds k)).mono fun _ e _ => e
    exact Eventually.of_forall (fun _ e => (k e).elim)
  have A := (eventually_all_finite (Set.finite_Iio N)).mpr
    (fun j _ => (eventually_all_finite (d j)).mpr (fun g _ => B j g))
  filter_upwards [A,eventually_nhdsWithin_of_eventually_nhds (le_mem_nhds v)] with r E F
  intro j _ g k R
  rcases lt_or_ge j N with Z|Z
  · exact E j Z g k R
  rw [functional_eq]
  exact le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (upper_eval (m j g k) _) (wp S i).le)) (inv_pos.mpr p).le)
    ((w j Z).le.trans F)

end
end InfiniteFamilies.Coordinate.OrderedPairs
