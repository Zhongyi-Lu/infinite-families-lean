import InfiniteFamilies.MassPools

/-! On usable blocks any slice of the prescribed size takes enough
weight, whereas the trace on a face costs at most the face's share. -/

namespace InfiniteFamilies.Coordinate
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Crossing
open Density
variable {F : Set (Finset ℕ)} {w : ℕ → ℝ} {A : Set ℕ}

variable {q : ℕ → ℝ} {η : ℝ}

variable {n j : ℕ} {s : Finset ℕ} {R : ℝ}

theorem dyadic_bounds (h : Antitone w) (nn : ∀ x, 0 ≤ w x)
    {v : Finset ℕ} (sub : v ⊆ dyadic j) :
    condensed w (j+1)/2 * ((v.card:ℝ) / 2^j) ≤ mass v w ∧
    mass v w ≤ condensed w j * ((v.card:ℝ) / 2^j) := by
  have a : (v.card:ℝ) * w (2^(j+1)) ≤ mass v w := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx => ?_
    exact (h (mem_Ico.mp (sub hx)).2.le).trans (le_abs_self _)
  have b : mass v w ≤ (v.card:ℝ) * w (2^j) :=
    mass_le_card fun x hx => by rw [abs_of_nonneg (nn x)]; exact h (mem_Ico.mp (sub hx)).1
  unfold condensed
  rw [pow_succ (2:ℝ)]
  constructor
  · apply le_trans _ a
    exact le_of_eq (by field_simp)
  · apply le_trans b
    exact le_of_eq (by field_simp)

def thin (n : ℕ) (d : Finset ℕ) := d.biUnion (slice n)

theorem thin_share (late : ∀ j ∈ s, n ≤ j) (j : ℕ) :
    mass (thin n s) (blockRow j) ≤ 1 / (2:ℝ)^n := by
  rw [block_mass]
  have hit (x) (hx : x ∈ thin n s ∩ dyadic j) : j ∈ s ∧ x ∈ slice n j := by
    obtain ⟨a,b⟩ := mem_inter.mp hx
    obtain ⟨i,hi,mem⟩ := mem_biUnion.mp a
    have e : j = i := by
      by_contra ne
      exact disjoint_left.mp (apart _ _ ne) b (slice_sub _ _ mem)
    subst j
    exact ⟨hi,mem⟩
  by_cases h : (thin n s ∩ dyadic j).Nonempty
  · obtain ⟨x,hx⟩ := h
    rw [← slice_share (late j (hit x hx).1)]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (fun i hi => (hit i hi).2))) (by positivity)
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,zero_div]
  positivity

theorem thin_mass (h : Antitone w) (nn : ∀ x, 0 ≤ w x) (late : ∀ j ∈ s, n ≤ j)
    (good : ∀ j ∈ s, condensed w j ≤ 2 * condensed w (j+1)) :
    (∑ j ∈ s, condensed w j) / (4 * 2^n) ≤ mass (thin n s) w := by
  have ds : (s : Set ℕ).PairwiseDisjoint (slice n) :=
    fun i _ j _ ne => (apart _ _ ne).mono (slice_sub _ _) (slice_sub _ _)
  rw [mass,thin,sum_biUnion ds,sum_div]
  refine sum_le_sum fun j hj => ?_
  apply le_trans _ (dyadic_bounds h nn (slice_sub _ _)).1
  rw [slice_share (late j hj)]
  field_simp
  linarith [good j hj]

theorem thin_trace (h : Antitone w) (nn : ∀ x, 0 ≤ w x)
    {d : ℕ → Finset ℕ} {i : ℕ} (sub : s ⊆ d i) (t : Finset ℕ) (n : ℕ) :
    mass (thin n s ∩ t) w ≤ (∑ j ∈ s, condensed w j) * menu d i (t : Set ℕ) := by
  have ds : (s : Set ℕ).PairwiseDisjoint (slice n) :=
    fun a _ b _ ne => (apart _ _ ne).mono (slice_sub _ _) (slice_sub _ _)
  rw [← masked_mass,mass,thin,sum_biUnion ds,sum_mul]
  refine sum_le_sum fun j hj => ?_
  change mass (slice n _) (fun x => if x ∈ t then w x else 0) ≤ _
  rw [masked_mass]
  have bound (A : Set ℕ) {v : Finset ℕ} (hv : v ⊆ dyadic j) (a : (v : Set ℕ) ⊆ A) :
      (v.card:ℝ) / 2^j ≤ share j A := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Nat.cast_le.mpr (card_le_card (fun _ hx => mem_filter.mpr ⟨hv hx,a hx⟩))
  have sv : slice n j ∩ t ⊆ dyadic j := inter_subset_left.trans (slice_sub _ _)
  apply (dyadic_bounds h nn sv).2.trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (nn _))
  exact (bound _ sv (fun _ hx => (mem_inter.mp hx).2)).trans (share_le_menu (sub hj) _)

end Crossing
end
end InfiniteFamilies.Coordinate
