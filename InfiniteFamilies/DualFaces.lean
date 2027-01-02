import InfiniteFamilies.DualCoordinates

/-! Realizing controlled coefficient sequences and signed faces. -/
namespace InfiniteFamilies.Coordinate.Boundary
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {F : Set (Finset ℕ)} {hf : FullCover F} {s t : Finset ℕ} {i j n : ℕ}

variable {a b : ℕ → ℝ} {C D : ℝ}

theorem Control.mono (h : Control hf a C) (l : ∀ i, |b i| ≤ |a i|) (e : C ≤ D) :
    Control hf b D := by
  intro x s
  exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (l i) (abs_nonneg _)).trans
    ((h x s).trans (mul_le_mul_of_nonneg_right e (norm_nonneg _)))

theorem Control.series (h : Control hf a C) (x : Dual.X hf) :
    Summable (fun i => x.val i * a i) :=
  (summable_of_sum_le (f := fun i => |x.val i * a i|) (fun _ => abs_nonneg _)
    (fun s => show _ ≤ C * ‖x‖ by simpa only [abs_mul] using h x s)).of_abs

def form (h : Control hf a C) : Dual.X hf →ₗ[ℝ] ℝ where
  toFun x := ∑' i, x.val i * a i
  map_add' x y := by
    change (∑' i, (x.val i+y.val i)*a i) = _
    simp_rw [add_mul]
    exact (h.series x).tsum_add (h.series y)
  map_smul' c x := by
    change (∑' i, c*x.val i*a i) = c * _
    simp_rw [mul_assoc]
    exact (h.series x).tsum_mul_left c

def functional (h : Control hf a C) : Dual.Star hf :=
  (form h).mkContinuous C fun x => by
    change ‖∑' i, x.val i * a i‖ ≤ _
    refine (norm_tsum_le_tsum_norm (h.series x).norm).trans ?_
    apply (h.series x).norm.tsum_le_of_sum_le
    intro s
    simpa only [Real.norm_eq_abs,abs_mul] using h x s

theorem cf_functional (h : Control hf a C) (i) : cf (functional h) i = a i := by
  change (∑' j, (unit hf i).val j * a j) = _
  simp [unit_val]

def Face (F : Set (Finset ℕ)) (A : Set ℕ) : Prop :=
  ∀ s : Finset ℕ, (s : Set ℕ) ⊆ A → s ∈ F

theorem face_iff (hf : FullCover F) (A : Set ℕ) :
    Face F A ↔ A.boolIndicator ∈ closure (plot F) := by
  rw [plot_iff hf,bits_indicator]
  rfl

def W (hf : FullCover F) : Set (Dual.Star hf) :=
  {f | ∃ z ∈ closure (plot F), ∀ i,
    (i ∈ bits z → |cf f i| = 1) ∧ (i ∉ bits z → cf f i = 0)}

theorem support {f : Dual.Star hf} (h : f ∈ W hf) :
    Face F {i | cf f i ≠ 0} := by
  obtain ⟨z,m,g⟩ := h
  exact fun t e => (plot_iff hf _).mp m _ fun i hi =>
    by_contra fun ni => e hi ((g i).2 ni)

theorem face_control (hf : FullCover F) (u : Face F {i | a i ≠ 0})
    (b : ∀ i, |a i| ≤ 1) : Control hf a 1 := by
  intro x s
  rw [one_mul]
  let t := s.filter fun i => a i ≠ 0
  have m : t ∈ F := u t fun _ hi => (mem_filter.mp hi).2
  have eq : (∑ i ∈ s, |x.val i| * |a i|) = ∑ i ∈ t, |x.val i| * |a i| := by
    symm
    refine sum_subset (filter_subset _ _) fun i hi ni => ?_
    simp [show a i = 0 from by_contra fun h => ni (mem_filter.mpr ⟨hi,h⟩)]
  rw [eq]
  exact (sum_le_sum fun i _ => mul_le_of_le_one_right (abs_nonneg _) (b i)).trans
    (x.below t m)

theorem signed (hf : FullCover F) (u : Face F {i | a i ≠ 0})
    (b : ∀ i, a i ≠ 0 → |a i| = 1) :
    ∃ f ∈ W hf, ∀ i, cf f i = a i := by
  have h := face_control hf u (fun i => by
    by_cases p : a i = 0
    · simp [p]
    exact (b i p).le)
  refine ⟨functional h,⟨_,(face_iff hf _).mp u,?_⟩,cf_functional h⟩
  intro i
  rw [bits_indicator,cf_functional]
  exact ⟨b i,not_not.mp⟩

theorem W_ball (hf : FullCover F) :
    W hf ⊆ Metric.closedBall (0 : Dual.Star hf) 1 := by
  intro f h
  rw [Metric.mem_closedBall,dist_zero_right]
  refine op_le zero_le_one (face_control hf (support h) ?_)
  obtain ⟨z,_,g⟩ := h
  intro i
  by_cases m : i ∈ bits z
  · exact ((g i).1 m).le
  simp [(g i).2 m]

end
end InfiniteFamilies.Coordinate.Boundary
