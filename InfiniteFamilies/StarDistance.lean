import InfiniteFamilies.StarCount

/-! The half-sum functional stays at distance at least one from every
functional missing all hands outside a bounded set of centers. -/
namespace InfiniteFamilies.Coordinate.StarBoundary
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {n i j : ℕ} {s t : Finset ℕ}

theorem obstruction (f : Y) (h : Miss f) : 1 ≤ ‖center - f‖ := by
  obtain ⟨k,g⟩ := h
  by_contra! small
  let z := ‖center - f‖
  have p : 0 < 2*(1-z) := by unfold z; linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (max (k:ℝ) (k/(2*(1-z))))
  have l := (le_max_left _ _).trans_lt hn
  have kn : k < n := by exact_mod_cast l
  have w := (div_lt_iff₀ p).mp ((le_max_right _ _).trans_lt hn)
  obtain ⟨s,cs,r⟩ := g n
  let t := vertices n \ s
  have c : 2*(n+1) ≤ t.card + k := by
    have a := card_sdiff_add_card_inter (vertices n) s
    rw [vertices,card_range] at a
    have b : (range (2*(n+1)) ∩ s).card ≤ s.card := card_le_card inter_subset_right
    unfold t vertices
    omega
  have y : (center - f) (test n t) = ((t.card.choose (n+1) : ℕ) : ℝ)/2 := by
    rw [test,map_sum]
    have e : ∀ u ∈ t.powersetCard (n+1), (center-f) (unit (code n u)) = 1/2 := by
      intro u hu
      have us := (mem_powersetCard.mp hu).1
      have sub : u ∈ cards n := powersetCard_mono sdiff_subset hu
      have d : Disjoint u s := disjoint_left.mpr fun i hi => (mem_sdiff.mp (us hi)).2
      change center (unit (code n u)) - f (unit (code n u)) = _
      rw [center_unit,r u sub d,sub_zero]
    rw [sum_congr rfl e,sum_const,nsmul_eq_mul,card_powersetCard]
    ring
  have b := (center-f).le_opNorm (test n t)
  rw [y,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at b
  have bound := b.trans (mul_le_mul_of_nonneg_left
    (test_norm (n := n) (t := t) sdiff_subset) (norm_nonneg _))
  have pos : 0 < ((t.card-1).choose n : ℝ) := by
    exact_mod_cast Nat.choose_pos (show n ≤ t.card - 1 by omega)
  have id : (t.card : ℝ) * ((t.card-1).choose n : ℝ) =
      (t.card.choose (n+1) : ℝ) * ((n:ℝ)+1) := by
    have a := Nat.add_one_mul_choose_eq (t.card-1) n
    rw [show t.card-1+1=t.card by omega] at a
    exact_mod_cast a
  have q : (t.card : ℝ) ≤ 2 * z * ((n:ℝ)+1) := by
    apply le_of_mul_le_mul_right _ pos
    rw [id]
    unfold z
    nlinarith [mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ (n:ℝ)+1)]
  have a : 2*((n:ℝ)+1) ≤ t.card + (k:ℝ) := by exact_mod_cast c
  linarith

end
end InfiniteFamilies.Coordinate.StarBoundary
