import InfiniteFamilies.PairHalfPoint

/-! A sharp endpoint. Half is approached but cannot be attained at arbitrarily small points. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

namespace Thin

variable {x : X S}

theorem impossible (D : Thin S x) : ¬ Admits x (1/2) := by
  rintro ⟨_,e,m,h⟩
  obtain ⟨n,l,f,p,rfl⟩ := atom_iff.mp m
  have a : n < n+1 := by omega
  have b := (norm_pair _ _).mp h n (n+1) a
  rw [map_sub,map_sub,map_smul,map_smul,peak_at,peak_at,amplitude_top l,
    amplitude_after a,zero_smul,smul_zero,sub_zero,smul_smul] at b
  have r := D.against n f p (1/2 * (1 + weight S n)) (by have := wp S n; positivity)
  linarith [mul_pos (wp S n) (D.nonzero (n+1) (l.trans_lt a))]

theorem large_amp (l : S.start ≤ i) (u : i ≤ n) : 1-S.c ≤ amplitude S n i := by
  rcases u.eq_or_lt with rfl|h
  · rw [amplitude_top l]
    linarith [wp S i,S.pos]
  rw [amplitude_before l h]
  linarith [(mul_le_of_le_one_right (wp S i).le (wo S n).le).trans (wc S i)]

theorem feasible (D : Thin S x) (p : 1/4 ≤ a) (q : a < 1/2) : Admits x a := by
  have P : 0 ≤ a := by linarith
  have U : 0 < 1-2*a := by linarith
  obtain ⟨N,w⟩ := eventually_atTop.1 ((vanishes x).norm.eventually
    (gt_mem_nhds (show ‖(0:Y S)‖ < 1-2*a by simpa using U)))
  let n := max N S.start
  let y := x - a • peak S n D.f
  have v (i) : ‖block S i y‖ ≤ a*amplitude S n i + (1-2*a) := by
    by_cases l : S.start ≤ i
    · unfold y
      rw [map_sub,map_smul,peak_at,smul_smul]
      rcases le_or_gt i n with h|h
      · apply le_trans _ (le_add_of_nonneg_right U.le)
        apply D.along
        have B := mul_le_mul p (large_amp l h) (sub_nonneg.mpr S.small.le) P
        linarith
      rw [amplitude_after h,mul_zero,zero_smul,sub_zero,zero_add]
      exact (w i ((le_max_left _ _).trans h.le)).le
    rw [before _ (lt_of_not_ge l),norm_zero]
    exact add_nonneg (mul_nonneg P (amp_nonneg _ _ _)) U.le
  refine ⟨P,peak S n D.f,peak_extreme D.ext (le_max_right _ _),(norm_pair y _).mpr ?_⟩
  intro i j l
  linarith [v i,mul_le_mul_of_nonneg_left (v j) (wp S i).le,
    mul_le_mul_of_nonneg_left (amp_pair S n i j l) P]

theorem value (D : Thin S x) : coefficient x = 1/2 := by
  refine le_antisymm (coeff_le (by norm_num) ?_) ?_
  · intro s m
    exact le_of_not_gt (fun h => D.impossible (adm_smaller m (by norm_num) h.le))
  by_contra! h
  obtain ⟨s,p,q⟩ := exists_between (max_lt h (by norm_num : (1:ℝ)/4 < 1/2))
  exact (max_lt_iff.mp p).1.not_ge (adm_coeff (D.feasible (max_lt_iff.mp p).2.le q))

end Thin

theorem half_sharp (u : Spare S) (p : 0 < ε) :
    ∃ x : X S, ‖x‖ < ε ∧ coefficient x = 1/2 ∧ ¬ Admits x (1/2) := by
  obtain ⟨x,h,⟨D⟩⟩ := thin_exists u p
  exact ⟨x,h,D.value,D.impossible⟩

end
end InfiniteFamilies.Coordinate.OrderedPairs
