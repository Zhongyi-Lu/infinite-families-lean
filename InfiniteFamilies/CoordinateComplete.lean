import InfiniteFamilies.CoordinateNorm

/-! Completeness and finite truncations for the coordinate model. -/

namespace InfiniteFamilies.Coordinate
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {α : Type*} {F : Set (Finset α)} {H : Set α} {hf : FullCover F}

namespace Space
variable [Nonempty α]

private theorem cauchy_eval {u : ℕ → Space hf H} (hu : CauchySeq u) (i : α) :
    CauchySeq fun n => (u n).val i := by
  refine Metric.cauchySeq_iff.mpr fun ε e => ?_
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu ε e
  refine ⟨N,fun m hm n hn => ?_⟩
  rw [Real.dist_eq]
  exact ((u m-u n).coord_le i).trans_lt (by rw [← dist_eq_norm]; exact hN m hm n hn)

private theorem cauchy_bound {u : ℕ → Space hf H} (hu : CauchySeq u)
    {x : α → ℝ} (hx : ∀ i, Tendsto (fun n => (u n).val i) atTop (𝓝 (x i)))
    {ε : ℝ} (e : 0 < ε) :
    ∃ N, ∀ n ≥ N, Below F ((u n).val - x) ε := by
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu ε e
  refine ⟨N,fun n hn s hs => ?_⟩
  have lim : Tendsto (fun m => mass s ((u n).val - (u m).val)) atTop
      (𝓝 (mass s ((u n).val - x))) :=
    tendsto_finsetSum s fun i _ => (tendsto_const_nhds.sub (hx i)).abs
  refine le_of_tendsto lim ((eventually_ge_atTop N).mono fun m hm => ?_)
  have bd := (hN n hn m hm).le
  rw [dist_eq_norm,norm_le_iff,val_sub] at bd
  exact bd s hs

instance complete : CompleteSpace (Space hf H) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  choose x hx using (fun i => cauchySeq_tendsto_of_complete (cauchy_eval hu i))
  have valid : InSubspace F H x := by
    constructor
    · intro i out
      exact tendsto_nhds_unique (hx i) (tendsto_const_nhds.congr
        (fun n => ((u n).valid.1 i out).symm))
    intro ε e
    obtain ⟨N,hN⟩ := cauchy_bound hu hx (half_pos e)
    obtain ⟨d,hd⟩ := (u N).valid.2 _ (half_pos e)
    refine ⟨d,fun s hs dis => ?_⟩
    have tri : mass s x ≤ mass s (u N).val + mass s ((u N).val - x) := by
      unfold mass
      rw [← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [Pi.sub_apply]
      linarith [abs_sub_abs_le_abs_sub (x i) ((u N).val i),abs_sub_comm (x i) ((u N).val i)]
    linarith [hN N le_rfl s hs, hd s hs dis]
  refine ⟨make hf valid,Metric.tendsto_atTop.mpr fun ε e => ?_⟩
  obtain ⟨N,hN⟩ := cauchy_bound hu hx (half_pos e)
  refine ⟨N,fun n hn => ?_⟩
  rw [dist_eq_norm]
  exact ((norm_le_iff _ _).mpr (hN n hn)).trans_lt (half_lt_self e)

omit [Nonempty α] in
theorem finite_mem {x : α → ℝ} (supp : ∀ i, i ∉ H → x i = 0)
    {s : Finset α} (fin : ∀ i, i ∉ s → x i = 0) : InSubspace F H x := by
  refine ⟨supp,fun ε e => ⟨s,fun t _ dis => ?_⟩⟩
  have eq : mass t x = 0 := sum_eq_zero fun i hi =>
    abs_eq_zero.mpr (fin i (disjoint_left.mp dis hi))
  exact eq.le.trans e.le

def trunc (u : Space hf H) (s : Finset α) : Space hf H :=
  make hf (x := fun i => if i ∈ s then u.val i else 0) (finite_mem
    (fun i hi => by simp [u.valid.1 i hi]) (s := s) (fun i hi => by simp [hi]))

theorem trunc_le (u : Space hf H) (s : Finset α) : ‖u.trunc s‖ ≤ ‖u‖ := by
  apply (norm_le_iff _ _).mpr
  intro t ht
  refine (sum_le_sum fun i _ => ?_).trans (u.below _ ht)
  change |if i ∈ s then u.val i else 0| ≤ |u.val i|
  split <;> simp

theorem tendsto_trunc (u : Space hf H) : Tendsto u.trunc atTop (𝓝 u) := by
  refine Metric.tendsto_atTop.mpr fun ε e => ?_
  obtain ⟨d,hd⟩ := u.valid.2 _ (half_pos e)
  refine ⟨d,fun s hs => ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self e)
  rw [norm_le_iff,val_sub]
  intro t ht
  rw [← mass_split t s]
  have eq : mass (t ∩ s) ((u.trunc s).val - u.val) = 0 := by
    apply sum_eq_zero
    intro i hi
    change |(if i ∈ s then u.val i else 0) - u.val i| = 0
    simp [(mem_inter.mp hi).2]
  rw [eq,add_zero]
  apply le_trans _ (hd (t \ s) (hf.2 _ ht _ sdiff_subset)
    (disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hi).2 (hs hj)))
  apply sum_le_sum
  intro i hi
  change |(if i ∈ s then u.val i else 0) - u.val i| ≤ |u.val i|
  simp [(mem_sdiff.mp hi).2]

end Space
end
end InfiniteFamilies.Coordinate
