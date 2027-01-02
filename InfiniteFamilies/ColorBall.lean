import InfiniteFamilies.ColorAvoidance

/-! The closed convex hull of signed faces contains the ball of the target radius. -/
namespace InfiniteFamilies.Coordinate.ColorStars
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure
variable {n i j k l : ℕ} {s t : Finset ℕ}

variable {r : ℕ → ℕ} {α : ℝ} {q m : ℕ}

def hull (r) := closure (convexHull ℝ (W (cover r)))

theorem quota_has_colors (p : 0 < α) : ∃ k, Colors (family (quota α)) k := by
  obtain ⟨k,h⟩ := exists_nat_gt (1/α)
  exact ⟨k,quota_colors ((div_lt_iff₀ p).mp h).le⟩

theorem lower_ball (p : 0 ≤ α) (u : α ≤ 1) :
    Metric.closedBall (0 : Y (quota α)) α ⊆ hull (quota α) := by
  intro f b
  rw [Metric.mem_closedBall,dist_zero_right] at b
  rcases p.eq_or_lt with e|e
  · have z := norm_le_zero_iff.mp (b.trans_eq e.symm)
    rw [z]
    apply subset_closure
    apply subset_convexHull
    refine ⟨_,(face_iff (cover (quota α)) ∅).mp ?_,?_⟩
    · intro s sub
      exact (cover _).2 _ ((cover _).1 0) s (sub.trans (Set.empty_subset _))
    intro i
    rw [bits_indicator]
    exact ⟨fun m => m.elim,fun _ => rfl⟩
  obtain ⟨k,c⟩ := quota_has_colors e
  apply Metric.mem_closure_iff.mpr
  intro ε l
  obtain ⟨q,z,bound⟩ := precision k l
  obtain ⟨g,a,d⟩ := round_approx c f z (quota_round p u q f b)
  exact ⟨g,a,by rw [dist_eq_norm]; exact d.trans_lt bound⟩

theorem frac_limit (c : ℝ) :
    Tendsto (fun n : ℕ => c * (1 - ((n:ℝ)+2)⁻¹)) atTop (𝓝 c) := by
  have s : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ))
      (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have e := tendsto_inv_atTop_zero.comp s
  simpa [Function.comp_def] using
    (tendsto_const_nhds (x := c)).mul ((tendsto_const_nhds (x := (1:ℝ))).sub e)

def High (f : Y r) :=
  ∀ n, ∀ s ∈ cards n, ∀ i < n+1, cf f (code n s i) = 1 - ((n:ℝ)+2)⁻¹

theorem high_norm {f : Y r} (b : ‖f‖ ≤ 1) (h : High f) : ‖f‖ = 1 := by
  apply le_antisymm b
  apply le_of_tendsto (frac_limit 1)
  refine Eventually.of_forall fun n => ?_
  obtain ⟨s,d,_⟩ := unused (t := ∅) (n := n) (by simp)
  rw [one_mul,← h n s d 0 (Nat.succ_pos _)]
  exact (le_abs_self _).trans (cf_le _ _)

theorem quota_upper (p : 0 ≤ α) (n) :
    (quota α n:ℝ) / ((n:ℝ)+1) ≤ α + ((n:ℝ)+1)⁻¹ := by
  have z : 0 < (n:ℝ)+1 := by positivity
  rw [div_le_iff₀ z,add_mul,inv_mul_cancel₀ z.ne',mul_comm α]
  exact (Nat.ceil_lt_add_one (show 0 ≤ ((n:ℝ)+1)*α by positivity)).le

theorem ray_lower (p : 0 ≤ α) {f : Y (quota α)} (h : High f) (c : ℝ)
    {g : Y (quota α)} (b : g ∈ hull (quota α)) : c - α ≤ ‖c • f - g‖ := by
  have cl : IsClosed {x : Y (quota α) | c - α ≤ ‖c • f - x‖} :=
    isClosed_le continuous_const (continuous_const.sub continuous_id).norm
  refine closure_minimal (fun x hx => ?_) cl b
  have s : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ))
      (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have l := (frac_limit c).sub
    ((tendsto_const_nhds (x := α)).add (tendsto_inv_atTop_zero.comp s))
  rw [add_zero] at l
  change c - α ≤ ‖c • f - x‖
  apply le_of_tendsto l
  obtain ⟨m,d⟩ := small_copy hx
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨s,v,i,a,u⟩ := d n hn
  have e := (le_abs_self _).trans (cf_le (c • f - x) (code n s i))
  change c * cf f (code n s i) - cf x (code n s i) ≤ _ at e
  rw [h n s v i a] at e
  exact (sub_le_sub_left (u.trans (quota_upper p n)) _).trans e

end
end InfiniteFamilies.Coordinate.ColorStars
