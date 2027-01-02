import InfiniteFamilies.PooledSlices

/-! Approximate the convex coefficients by sums of small condensed terms. -/

namespace InfiniteFamilies.Coordinate
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Crossing
open Density
variable {F : Set (Finset ℕ)} {w : ℕ → ℝ} {A : Set ℕ}

variable {q : ℕ → ℝ} {η : ℝ}

variable {R : ℝ} {s : Finset ℕ} {b : ℕ → ℝ} {v : ℕ → Finset ℕ}

theorem Pools.choose (P : Pools q R) (pos : 0 ≤ R)
    (nn : ∀ i ∈ s, 0 ≤ b i) (one : ∑ i ∈ s, b i = 1) :
    ∃ v : ℕ → Finset ℕ, (∀ i ∈ s, v i ⊆ P.d i) ∧
      (∀ i ∈ s, (∑ j ∈ v i, q j) ≤ R * b i) ∧
      R - 1 ≤ ∑ j ∈ s.biUnion v, q j := by
  have ex (i) (hi : i ∈ s) :=
    approximate_sum (d := P.d i) (mul_nonneg pos (nn i hi))
      ((mul_le_of_le_one_right pos ((single_le_sum nn hi).trans_eq one)).trans (P.large i))
      (fun j hj => (P.good i j hj).1) (by positivity)
  choose! v sub cost cover using ex
  have ds : (s : Set ℕ).PairwiseDisjoint v :=
    fun i hi j hj ne => (P.apart _ _ ne).mono (sub i hi) (sub j hj)
  refine ⟨v,sub,cost,?_⟩
  rw [sum_biUnion ds]
  have a := sum_le_sum cover
  rw [← mul_sum,one,mul_one,sum_add_distrib] at a
  linarith [mesh_sum s]

theorem Pools.trace (P : Pools (condensed w) R) (h : Antitone w) (nn : ∀ x, 0 ≤ w x)
    (sub : ∀ i ∈ s, v i ⊆ P.d i)
    (cost : ∀ i ∈ s, (∑ j ∈ v i, condensed w j) ≤ R * b i) (t : Finset ℕ) (n : ℕ) :
    mass (thin n (s.biUnion v) ∩ t) w ≤ R * ∑ i ∈ s, b i * menu P.d i (t : Set ℕ) := by
  have ds : (s : Set ℕ).PairwiseDisjoint (fun i => thin n (v i)) := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,xa⟩ := mem_biUnion.mp hx
    obtain ⟨b,hb,xb⟩ := mem_biUnion.mp hy
    have ab : a ≠ b := by
      rintro rfl
      exact disjoint_left.mp (P.apart _ _ ne) (sub _ hi ha) (sub _ hj hb)
    exact disjoint_left.mp (Density.apart _ _ ab) (slice_sub _ _ xa) (slice_sub _ _ xb)
  have e : thin n (s.biUnion v) = s.biUnion fun i => thin n (v i) := by
    ext x
    simp only [thin,mem_biUnion]
    constructor
    · rintro ⟨j,⟨i,hi,hj⟩,hx⟩
      exact ⟨i,hi,j,hj,hx⟩
    rintro ⟨i,hi,j,hj,hx⟩
    exact ⟨j,⟨i,hi,hj⟩,hx⟩
  rw [e,← masked_mass,mass,sum_biUnion ds,mul_sum]
  refine sum_le_sum fun i hi => ?_
  change mass (thin n (v i)) (fun x => if x ∈ t then w x else 0) ≤ _
  rw [masked_mass,← mul_assoc]
  exact (thin_trace (d := P.d) h nn (sub i hi) t n).trans
    (mul_le_mul_of_nonneg_right (cost i hi) (menu_pos _ _ _))

theorem pools_evade (h : Antitone w) (nn : ∀ x, 0 ≤ w x)
    (div : ¬ Summable w) (low : ¬ PositiveLowerBound (condensed w))
    (hf : FullCover F) (z : ∀ A, ¬ HasCopy hf A → ZeroDensity A)
    {δ : ℝ} (pd : 0 < δ) (N : ℕ) :
    ∃ u : Finset ℕ, (∀ x ∈ u, N ≤ x) ∧ 1/8 ≤ mass u w ∧
      ∀ t ∈ F, ∀ v ∈ system w, mass (u ∩ t) v ≤ δ := by
  obtain ⟨n,hp⟩ := pow_unbounded_of_one_lt (max (1/δ) 2) (by norm_num : (1:ℝ) < 2)
  have r : (0:ℝ) < 2^n := by positivity
  have large := (le_max_right _ _).trans hp.le
  have small : 1 / (2:ℝ)^n ≤ δ := by
    rw [div_le_iff₀ r,mul_comm]
    exact (div_le_iff₀ pd).mp ((le_max_left _ _).trans hp.le)
  have dq : ¬ Summable (condensed w) := fun hc =>
    div ((summable_condensed_iff_of_nonneg nn (fun _ _ _ le => h le)).mp hc)
  obtain ⟨P⟩ := has_pools (q := condensed w) (fun i => mul_nonneg (by positivity) (nn _)) (growth h) dq low
    ((2:ℝ)^n)
  obtain ⟨s,b,late,pos,one,av⟩ :=
    menu_averages hf z P.d P.late (max N n) (div_pos pd r)
  obtain ⟨v,sub,cost,total⟩ := P.choose r.le pos one
  have far (j) (hj : j ∈ s.biUnion v) : max N n ≤ j := by
    obtain ⟨i,hi,a⟩ := mem_biUnion.mp hj
    exact (late i hi).trans (P.late _ _ (sub _ hi a))
  have past (j) (hj : j ∈ s.biUnion v) := (le_max_right _ _).trans (far j hj)
  refine ⟨thin n (s.biUnion v),?_,?_,?_⟩
  · intro x hx
    obtain ⟨j,hj,a⟩ := mem_biUnion.mp hx
    exact ((le_max_left _ _).trans (far _ hj)).trans (large_index (slice_sub _ _ a)).le
  · apply le_trans _ (thin_mass h nn past ?_)
    · rw [le_div_iff₀ (by positivity)]
      linarith
    intro j hj
    obtain ⟨i,hi,a⟩ := mem_biUnion.mp hj
    exact (P.good i j (sub _ hi a)).2
  rintro t ht u (rfl | ⟨j,rfl⟩)
  · apply (P.trace h nn sub cost t n).trans
    exact (mul_le_mul_of_nonneg_left (av t ht) r.le).trans_eq (mul_div_cancel₀ _ r.ne')
  exact (mass_mono _ inter_subset_left).trans ((thin_share past j).trans small)

end Crossing
end
end InfiniteFamilies.Coordinate
