import InfiniteFamilies.AmbientRadius

/-! Repeat each scalar coordinate on arbitrarily good obstructions to uniform approximation. -/
namespace InfiniteFamilies.Coordinate.SequenceHull
open Finset Filter Topology
open scoped Classical
noncomputable section
open Sections
open scoped ENNReal
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {n j : ℕ} {α ε : ℝ}

variable (r : Optimal (Rows X) α) {g : Rows X} {k : ℕ}

def sample (n : ℕ) := (local_gap r n).choose

theorem sample_le (n) : ‖sample r n‖ ≤ 1 := (local_gap r n).choose_spec.1

theorem copy_le (a : Sequences) (n : ℕ) :
    ‖a (Nat.unpair n).1 • sample r n‖ ≤ ‖a‖ := by
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (sample_le r n)).trans (seq_le _ _)

def copies : Sequences →ₗ[ℝ] Rows X where
  toFun a := pack _ (copy_le r a)
  map_add' a b := by
    apply lp.ext
    funext n
    exact add_smul (a (Nat.unpair n).1) (b (Nat.unpair n).1) (sample r n)
  map_smul' t a := by
    apply lp.ext
    funext n
    exact mul_smul t (a (Nat.unpair n).1) (sample r n)

theorem copies_test (a : Sequences) (m : g ∈ averages (atoms (Rows X)) k) (l : k ≤ n)
    (d : a (Nat.unpair n).1 ≤ scale n) :
    a (Nat.unpair n).1 ≤ ‖copies r a - g‖ + α + slack n := by
  let c := a (Nat.unpair n).1
  have b := (local_gap r n).choose_spec.2 (g n) (avg_mono _ l (avg_row m n))
  change scale n - (α + slack n) ≤ ‖scale n • sample r n - g n‖ at b
  have e : scale n • sample r n - g n =
      (scale n - c) • sample r n + (c • sample r n - g n) := by module
  rw [e] at b
  have h := b.trans (norm_add_le _ _)
  have z : 0 ≤ scale n - c := sub_nonneg.mpr d
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg z] at h
  have t : ‖c • sample r n - g n‖ ≤ ‖copies r a - g‖ := row_bound _ n
  change c ≤ _
  linarith [mul_le_of_le_one_right z (sample_le r n)]

theorem copies_upper (a : Sequences) (m : g ∈ averages (atoms (Rows X)) k) (i : ℕ) :
    a i ≤ ‖copies r a - g‖ + α := by
  let q := fun n => Nat.pair i n
  have s : Tendsto q atTop atTop := tendsto_atTop_mono (Nat.right_le_pair i) tendsto_id
  have tend : Tendsto (fun n : ℕ => (q n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp s
  have t : Tendsto (fun n => (q n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tend
  have b := (tendsto_const_nhds (x := ‖copies r a - g‖ + α)).add
    (tendsto_inv_atTop_zero.comp t)
  rw [add_zero] at b
  apply ge_of_tendsto b
  filter_upwards [s.eventually (eventually_ge_atTop k),tend.eventually (eventually_ge_atTop (a i))]
    with n h e
  have z : (Nat.unpair (q n)).1 = i := by simp [q]
  have l : a (Nat.unpair (q n)).1 ≤ scale (q n) := by
    rw [z]
    exact e.trans (le_add_of_nonneg_right (by norm_num))
  have j := copies_test r a m h l
  rw [z] at j
  exact j

theorem copies_lower (a : Sequences) (m : g ∈ body (Rows X)) :
    ‖a‖ - α ≤ ‖copies r a - g‖ := by
  have d : IsClosed {x : Rows X | ‖a‖ - α ≤ ‖copies r a - x‖} :=
    isClosed_le continuous_const (continuous_const.sub continuous_id).norm
  unfold body at m
  rw [avg_closure] at m
  refine closure_minimal (fun x hx => ?_) d m
  obtain ⟨k,l⟩ := Set.mem_iUnion.mp hx
  change ‖a‖ - α ≤ ‖copies r a - x‖
  rw [sub_le_iff_le_add]
  apply lp.norm_le_of_forall_le'
  intro i
  have h := copies_upper r (-a) (avg_neg l) i
  rw [map_neg,neg_sub_neg,norm_sub_rev] at h
  change -a i ≤ _ at h
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨neg_le.mp h,copies_upper r a l i⟩

def worstEmbedding : Sequences →ₗᵢ[ℝ] Rows X where
  toLinearMap := copies r
  norm_map' := by
    intro a
    change ‖copies r a‖ = ‖a‖
    have b : ‖copies r a‖ ≤ ‖a‖ := lp.norm_le_of_forall_le (norm_nonneg _) (copy_le r a)
    refine le_antisymm b (le_of_not_gt fun z => ?_)
    let c := (α+1) / (‖a‖-‖copies r a‖)
    have d := sub_pos.mpr z
    have l : 0 < c := div_pos (by linarith [r.nonneg]) d
    have m := copies_lower r (c • a) r.zero
    rw [sub_zero,map_smul,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos l] at m
    have e : c*(‖a‖-‖copies r a‖) = α+1 := div_mul_cancel₀ _ d.ne'
    nlinarith

end
end InfiniteFamilies.Coordinate.SequenceHull
