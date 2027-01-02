import InfiniteFamilies.ColorCards

/-! Averaging vertex stars gives local dual coefficients tending to one. -/
namespace InfiniteFamilies.Coordinate.ColorStars
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure
variable {n i j k l : ℕ} {s t : Finset ℕ}

variable {r : ℕ → ℕ}

theorem star_mem (a : s ⊆ levels.D n) {v : ℕ}
    (h : ∀ i ∈ s, v ∈ hand n i) : s ∈ family r := by
  intro m
  refine Or.inl ⟨v,fun i hi => ?_⟩
  obtain ⟨l,r⟩ := mem_inter.mp hi
  rw [unique i l (a r)]
  exact h i r

def fraction (n : ℕ) : ℝ := (width n : ℝ) / (width n + (n+1) : ℕ)

theorem fraction_eq (n) : fraction n = 1 - ((n:ℝ)+2)⁻¹ := by
  have v : 0 < (n:ℝ)+2 := by positivity
  unfold fraction width
  push_cast
  field_simp
  ring

theorem local_average (r n) :
    LocalBall (family r) (levels.D n) (fun _ => fraction n) := by
  intro x
  let D := levels.D n
  let A := fun v => D.filter fun i => v ∈ hand n i
  let f := fun v => mass (A v) x
  obtain ⟨v,_,h⟩ := exists_max_image (vertices n) f (by simp [vertices])
  have eq : ∑ j ∈ vertices n, f j = (width n:ℝ)*mass D x := by
    unfold f A mass
    simp_rw [sum_filter]
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    obtain ⟨sub,d⟩ := mem_powersetCard.mp (hand_valid n i)
    rw [← sum_filter,show (vertices n).filter (· ∈ hand n i) = hand n i by
      ext l; simp only [mem_filter]; exact and_iff_right_of_imp fun r => sub r,
      sum_const,nsmul_eq_mul,d]
  have b := sum_le_card_nsmul _ _ _ h
  rw [eq,vertices,card_range,nsmul_eq_mul] at b
  have z : (0:ℝ) < ((width n+(n+1):ℕ):ℝ) := by positivity
  refine ⟨A v,filter_subset _ _,star_mem (v := v) (filter_subset _ _)
    (fun i hi => (mem_filter.mp hi).2),?_⟩
  rw [← sum_mul,abs_of_nonneg (show 0 ≤ fraction n by unfold fraction; positivity)]
  change mass D x * fraction n ≤ f v
  unfold fraction
  rw [← mul_div_assoc,div_le_iff₀ z,mul_comm (mass D x),mul_comm (f v)]
  exact b

theorem high_center (r) :
    ∃ f : Dual.Star (cover r), ‖f‖ ≤ 1 ∧
      ∀ n, ∀ s ∈ cards n, ∀ i < n+1, cf f (code n s i) = 1 - ((n:ℝ)+2)⁻¹ := by
  obtain ⟨f,b,h⟩ := (independent r).assemble (cover r) _ (local_average r)
  exact ⟨f,b,fun n s hs i hi => (h n _ (at_level hs hi)).trans (fraction_eq n)⟩

theorem unused (d : t.card ≤ n+1) : ∃ s ∈ cards n, Disjoint s t := by
  have a : width n ≤ ((vertices n) \ t).card := by
    have h := le_card_sdiff t (vertices n)
    unfold vertices at *
    rw [card_range] at h
    omega
  obtain ⟨s,b,e⟩ := exists_subset_card_eq a
  exact ⟨s,mem_powersetCard.mpr ⟨b.trans sdiff_subset,e⟩,
    disjoint_left.mpr fun i hi m => (mem_sdiff.mp (b hi)).2 m⟩

end
end InfiniteFamilies.Coordinate.ColorStars
