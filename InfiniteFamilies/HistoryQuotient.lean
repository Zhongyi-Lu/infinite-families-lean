import InfiniteFamilies.HistoryLift

/-! Iterated finite lifts give a quotient onto real ℓ². The preimage
bound holds for every constant strictly greater than eight. -/
namespace InfiniteFamilies.Coordinate.History
open Finset Filter Topology
open scoped Classical lp
noncomputable section
variable {s t h : Finset ℕ} {i j k n N : ℕ} {x g : ℕ → ℝ} {a b : ℝ}

theorem approximate (p : 0 < b) (a : H) :
    ∃ y : X, ‖y‖ ≤ 8 * ‖a‖ ∧ ‖a - quotient y‖ ≤ b * ‖a‖ := by
  by_cases e : a = 0
  · exact ⟨0,by simp [e],by simp [e]⟩
  have h := (lp.hasSum_single (by norm_num) a).tendsto_sum_nat
  obtain ⟨N,le⟩ := (Metric.tendsto_nhds.mp h _ (mul_pos p (norm_pos_iff.mpr e))).exists
  exact ⟨_,lift_bound a N,by rw [lift_image,← dist_eq_norm,dist_comm]; exact le.le⟩

theorem lift_exists (p : 0 < b) (l : b < 1) (a : H) :
    ∃ y : X, quotient y = a ∧ ‖y‖ ≤ (1-b)⁻¹ * (8 * ‖a‖) := by
  choose u cost err using approximate p
  let r : ℕ → H := Nat.rec a (fun _ z => z - quotient (u z))
  have step (n) : r (n+1) = r n - quotient (u (r n)) := rfl
  have decay (n) : ‖r n‖ ≤ b^n * ‖a‖ := by
    induction n with
    | zero => simp [r]
    | succ n ih =>
      rw [step,pow_succ',mul_assoc]
      exact (err _).trans (mul_le_mul_of_nonneg_left ih p.le)
  have h := hasSum_geometric_of_lt_one p.le l
  have y (n) : ‖u (r n)‖ ≤ b^n * (8 * ‖a‖) :=
    (cost _).trans ((mul_le_mul_of_nonneg_left (decay n) (by norm_num :
      (0:ℝ) ≤ 8)).trans_eq (by ring))
  have sm : Summable (fun n => ‖u (r n)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) y (h.summable.mul_right _)
  have zero : Tendsto r atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun n => norm_nonneg (r n)) decay
      (by simpa using (h.summable.tendsto_atTop_zero.mul_const ‖a‖))
  refine ⟨∑' n, u (r n),?_,?_⟩
  · have eq (N : ℕ) : quotient (∑ n ∈ range N, u (r n)) = a - r N := by
      induction N with
      | zero => simp [r]
      | succ n ih => rw [sum_range_succ,map_add,ih,step]; abel
    have t := quotient.continuous.continuousAt.tendsto.comp sm.of_norm.hasSum.tendsto_sum_nat
    exact tendsto_nhds_unique t (by
      simp_rw [Function.comp_def,eq]
      simpa using (tendsto_const_nhds (x := a)).sub zero)
  exact (norm_tsum_le_tsum_norm sm).trans ((sm.tsum_le_tsum y (h.summable.mul_right _)).trans_eq
    (h.mul_right _).tsum_eq)

theorem preimage_bound {C : ℝ} (l : 8 < C) (a : H) :
    ∃ y : X, quotient y = a ∧ ‖y‖ ≤ C * ‖a‖ := by
  have p : 0 < C := by linarith
  obtain ⟨y,eq,b⟩ := lift_exists (sub_pos.mpr ((div_lt_one p).mpr l))
    (sub_lt_self _ (show (0:ℝ) < 8/C by positivity)) a
  refine ⟨y,eq,b.trans_eq ?_⟩
  rw [sub_sub_cancel]
  field_simp

theorem quotient_onto : Function.Surjective quotient := by
  intro a
  obtain ⟨y,eq,_⟩ := preimage_bound (by norm_num : (8:ℝ) < 9) a
  exact ⟨y,eq⟩

end
end InfiniteFamilies.Coordinate.History
