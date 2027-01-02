import InfiniteFamilies.PrimalMass

/-! Two-sided sup norm estimates for finite linear combinations. -/
namespace InfiniteFamilies.Coordinate.LocalPrimal
open Finset Filter Topology
open scoped Classical ZeroAtInfty lp
noncomputable section
variable {F : Set (Finset ℕ)} {hf : FullCover F} {Y : Submodule ℝ (Dual.X hf)}
  {J : Set (Finset ℕ)} {i j n : ℕ} {s : Finset ℕ} {b ε : ℝ}

variable {N : ℕ} (u : Chain Y J N)

theorem late_combo (a : ℕ → ℝ) (d : Finset ℕ) : Late (combo u.y a d).val N := by
  intro j hj
  unfold combo
  induction d using Finset.induction_on with
  | empty => rw [sum_empty]; rfl
  | @insert i d hi ih =>
    rw [sum_insert hi]
    change a i * (u.y i).val.val j + (∑ k ∈ d, a k • u.y k).val.val j = 0
    have w : N ≤ u.c i := u.first.symm.le.trans (u.inc.monotone (Nat.zero_le _))
    rw [(u.ok i).2.1 _ (hj.trans_le w),ih,mul_zero,zero_add]

theorem upper (sub : J ⊆ F) {D : ℝ} (h : Controls Y J N D)
    (a : ℕ → ℝ) (d : Finset ℕ) (p : 0 ≤ b) (m : ∀ i ∈ d, |a i| ≤ b) :
    ‖combo u.y a d‖ ≤ (2*D)*b := by
  rw [show (2*D)*b = D*(b*2) by ring]
  apply h _ (late_combo u a d)
  intro s hs
  exact (estimate _ _ _ _ m).trans (mul_le_mul_of_nonneg_left (total u sub hs d) p)

theorem lower (a : ℕ → ℝ) (d : Finset ℕ) (hi : i ∈ d) :
    |a i| ≤ 2 * ‖combo u.y a d‖ := by
  obtain ⟨j,hj,m⟩ := exists_max_image d (fun j => |a j|) ⟨i,hi⟩
  let x := combo u.y a d
  let y := combo u.y a (d.erase j)
  have eq : a j • u.y j = x - y :=
    eq_sub_iff_add_eq.mpr (add_sum_erase d (fun k => a k • u.y k) hj)
  have r : mass (u.t j) y.val.val ≤ |a j| * (1/8) := by
    refine (estimate _ _ _ _ fun k hk => m k (mem_erase.mp hk).2).trans ?_
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine le_trans ?_ (err_sum (d.erase j))
    exact sum_le_sum fun k hk => solo u (mem_erase.mp hk).1
  have tr : mass (u.t j) (a j • u.y j : Y).val.val ≤ ‖x‖ + |a j| * (1/8) := by
    rw [eq,sub_eq_add_neg]
    apply (mass_add _ x.val.val (-y.val.val)).trans
    have e : mass (u.t j) (-y.val.val) = mass (u.t j) y.val.val := by simp [mass]
    rw [e]
    exact add_le_add (x.val.below _ (u.ok j).2.2.1) r
  change mass _ (a j • (u.y j).val.val) ≤ _ at tr
  rw [mass_smul] at tr
  have l := mul_le_mul_of_nonneg_left (u.ok j).2.2.2.1.le (abs_nonneg (a j))
  change |a i| ≤ 2 * ‖x‖
  linarith [m i hi,abs_nonneg (a j)]
end
end InfiniteFamilies.Coordinate.LocalPrimal
