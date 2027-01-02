import InfiniteFamilies.PairTriple

/-! Moving away from one point while preserving all active inequalities of a two-dimensional section. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

def prolong (x z : X S) (t : ℝ) := x + t • (x-z)

def validPair (x : X S) (i j : ℕ) :=
  ‖block S i x‖ + weight S i * ‖block S j x‖ ≤ 1 + weight S i

theorem small_step {x z : X S} (u : ‖x‖ ≤ 1) (l : i < j)
    (h : tight x i j → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → validPair (prolong x z t) i j) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t → validPair (prolong x z t) i j := by
  by_cases m : tight x i j
  · filter_upwards [ge_mem_nhds (show (0:ℝ)<1 by norm_num)] with t ht
    exact fun p => h m t p ht
  let g := fun (t : ℝ) => ‖block S i x + t • (block S i x - block S i z)‖ +
    weight S i * ‖block S j x + t • (block S j x - block S j z)‖
  have a : g 0 < 1 + weight S i := by
    simpa [g] using lt_of_le_of_ne (pair_bound u l) m
  have c : Continuous g := by unfold g; fun_prop
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds a)] with t ht
  intro _
  simpa only [prolong,validPair,map_add,map_smul,map_sub] using ht.le

theorem inward {x z : X S} (u : ‖x‖ ≤ 1)
    (h : ∀ i j, i < j → tight x i j → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      validPair (prolong x z t) i j) :
    ∃ t : ℝ, 0 < t ∧ ‖prolong x z t‖ ≤ 1 := by
  let L := Submodule.span ℝ ({x,z} : Set (X S))
  have : FiniteDimensional ℝ L := Module.Finite.span_of_finite ℝ (Set.toFinite _)
  have a : x ∈ L := Submodule.subset_span (by simp)
  have b : z ∈ L := Submodule.subset_span (by simp)
  obtain ⟨M,d⟩ := finite_pairs L
  have p (j : ℕ) :
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ i ∈ Set.Iio j, 0 ≤ t → validPair (prolong x z t) i j :=
    (eventually_all_finite (Set.finite_Iio j)).mpr fun i l => small_step u l (h i j l)
  have e := (eventually_all_finite (Set.finite_Iio M)).mpr (fun j _ => p j)
  obtain ⟨r,l,w⟩ := Metric.eventually_nhds_iff.mp e
  have q := half_pos l
  refine ⟨r/2,q,(d _ (L.add_mem a (L.smul_mem _ (L.sub_mem a b)))).mpr ?_⟩
  intro i j f g
  have v : dist (r/2) (0:ℝ) < r := by rw [Real.dist_eq,sub_zero,abs_of_pos q]; exact half_lt_self l
  exact w v j g i f q.le

theorem positive_step {x z : X S} (m : HasWeight z) (p : 0 < t)
    (h : ‖prolong x z t‖ ≤ 1) : HasWeight x := by
  have a : 0 < 1+t := by linarith
  have d := weight_mix m h (div_pos p a) (inv_pos.mpr a).le (by field_simp; ring)
  have e : (t/(1+t)) • z + (1+t)⁻¹ • prolong x z t = x := by
    rw [div_eq_inv_mul,← smul_smul,← smul_add]
    unfold prolong
    rw [inv_smul_eq_iff₀ a.ne']
    module
  exact e ▸ d

end
end InfiniteFamilies.Coordinate.OrderedPairs
