import InfiniteFamilies.PairLabels

/-! A near-unit coefficient floor controls synthesis and all block tails uniformly, regardless of block size. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

structure FloorBound (S : Model) (B : ℝ) : Prop where
  pos : 0 < B
  data : ∃ f : Y S, ‖f‖ ≤ 1 ∧ ∀ i, S.start ≤ slot S.P i → 1 ≤ B * cf f i

variable {B : ℝ}

theorem control_bound (u : FloorBound S B) (a : ℕ → ℝ) (v : 0 ≤ t)
    (early : ∀ i, slot S.P i < S.start → a i = 0) (h : ∀ i, |a i| ≤ t) :
    Control S.cover a (B*t) := by
  obtain ⟨f,b,d⟩ := u.data
  have p := u.pos
  refine (control ((B*t) • f)).mono (fun i => ?_) ?_
  · rcases lt_or_ge (slot S.P i) S.start with l|l
    · rw [early i l,abs_zero]; exact abs_nonneg _
    change |a i| ≤ |(B*t) * cf f i|
    exact (h i).trans (le_trans (by linarith [mul_le_mul_of_nonneg_right (d i l) v])
      (le_abs_self _))
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg p.le v)]
  exact mul_le_of_le_one_right (mul_nonneg p.le v) b

theorem inverse_bound (u : FloorBound S B) (x : X S) : ‖x‖ ≤ B*‖encode S x‖ := by
  have p := u.pos
  refine (norm_view x).trans (op_le (by positivity) ?_)
  refine control_bound u _ (norm_nonneg _) (fun _ => inactive x) fun i => ?_
  rcases lt_or_ge (slot S.P i) S.start with h|h
  · rw [inactive x h,abs_zero]; exact norm_nonneg _
  obtain ⟨n,rfl⟩ := label_onto h
  rw [← encode_at]
  exact seq_le _ _

def fill (S : Model) (x : nulls) (i : ℕ) :=
  if h : S.start ≤ slot S.P i then x.val ((labels S).symm ⟨i,h⟩) else 0

theorem fill_label (S : Model) (x : nulls) (n : ℕ) : fill S x (label S n) = x.val n := by
  rw [fill,dite_eq_left (label_live S n)]
  change x.val ((labels S).symm (labels S n)) = _
  rw [Equiv.symm_apply_apply]

theorem fill_early (x : nulls) (h : slot S.P i < S.start) : fill S x i = 0 := by
  simp [fill,not_le.mpr h]

theorem fill_bound (S : Model) (x : nulls) (i : ℕ) : |fill S x i| ≤ ‖x‖ := by
  unfold fill
  split
  · exact seq_le _ _
  rw [abs_zero]; exact norm_nonneg _

theorem local_size (u : FloorBound S B) {f : Y S} (h : S.start ≤ j) (v : 0 ≤ t)
    (m : ∀ i ∈ S.P.D j, |cf f i| ≤ t) : ‖part S j f‖ ≤ B*t := by
  refine op_le (mul_nonneg u.pos.le v) ?_
  apply control_bound u _ v
  · intro i l
    have e : i ∉ S.P.D j := fun a => l.not_ge (by rwa [slot_eq a])
    unfold part
    rw [cf_mask]
    simp [cut,e]
  intro i
  unfold part
  rw [cf_mask]
  by_cases a : i ∈ S.P.D j
  · simpa [cut,a] using m i a
  simpa [cut,a] using v

theorem fill_limit (u : FloorBound S B) (x : nulls) {f : Y S}
    (e : ∀ i, cf f i = fill S x i) :
    Tendsto (fun j => part S j f) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε d
  have p := u.pos
  have a : 0 < ε/2/B := by positivity
  obtain ⟨n,w⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp (mem_nulls.mp x.property) _ a)
  let k := (range n).sup (fun i => slot S.P (label S i))
  filter_upwards [eventually_ge_atTop S.start,eventually_gt_atTop k] with j l b
  rw [dist_zero_right]
  refine lt_of_le_of_lt (local_size u l a.le ?_) ?_
  · intro i hi
    obtain ⟨m,rfl⟩ := label_onto (S := S) (i := i) (by rwa [slot_eq hi])
    have z : n ≤ m := by
      by_contra! y
      have r : slot S.P (label S m) ≤ k :=
        le_sup (f := fun t => slot S.P (label S t)) (mem_range.mpr y)
      rw [slot_eq hi] at r
      exact b.not_ge r
    rw [e,fill_label]
    simpa [Real.dist_eq] using (w m z).le
  rw [mul_div_cancel₀ _ p.ne']
  exact half_lt_self d

theorem encode_onto (u : FloorBound S B) : Function.Surjective (encode S) := by
  intro x
  let f := functional (control_bound u _ (norm_nonneg _) (fun _ => fill_early x) (fill_bound S x))
  have e (i) : cf f i = fill S x i := cf_functional _ _
  have h : f ∈ carrier S := by
    refine ⟨fun i d => ?_,fill_limit u x e⟩
    rw [← (part S i).map_zero]
    apply part_eq.mpr
    intro j z
    rw [e,fill_early x (by rwa [slot_eq z])]
    rfl
  let y : X S := (⟨f,h⟩ : ↥(carrier S))
  refine ⟨y,Subtype.ext ?_⟩
  apply lp.ext
  funext i
  rw [encode_at]
  exact (e _).trans (fill_label S x i)

end
end InfiniteFamilies.Coordinate.OrderedPairs
