import InfiniteFamilies.PairNorm

/-! Contractive prefix maps with one enlarged block and a compensating reduction on each earlier block. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

theorem assemble_parts (S : Model) (f : ℕ → Y S) (h : ∀ i, ‖f i‖ ≤ r)
    (p : 0 ≤ r) :
    ∃ y : Y S, ‖y‖ ≤ r ∧ ∀ i, part S i y = part S i (f i) := by
  obtain ⟨y,d,e⟩ := assemble_bound S.independent p f h
  exact ⟨y,d,fun i => part_eq.mpr (e i)⟩

def amplitude (S : Model) (j i : ℕ) :=
  if i < S.start then (0:ℝ) else
  if i < j then 1 - weight S i * weight S j else
  if i = j then 1 + weight S j else 0

theorem amplitude_top (h : S.start ≤ j) : amplitude S j j = 1 + weight S j := by
  simp [amplitude,not_lt.mpr h]

theorem amplitude_after (h : j < i) : amplitude S j i = 0 := by
  simp [amplitude,h.not_gt,h.ne']

theorem amplitude_before (h : S.start ≤ i) (e : i < j) :
    amplitude S j i = 1 - weight S i * weight S j := by
  simp [amplitude,not_lt.mpr h,e]

theorem amp_nonneg (S : Model) (j i : ℕ) : 0 ≤ amplitude S j i := by
  have a := wp S i
  have b := wp S j
  unfold amplitude
  split_ifs <;> nlinarith [wo S i,wo S j]

theorem amp_other (S : Model) (u : i ≠ j) : amplitude S j i ≤ 1 := by
  unfold amplitude
  split_ifs <;> nlinarith [wp S i,wp S j]

theorem amp_bound (S : Model) (j i : ℕ) : amplitude S j i ≤ 1 + weight S j := by
  by_cases u : i = j
  · subst i
    simp only [amplitude,lt_self_iff_false,↓reduceIte]
    split_ifs <;> linarith [wp S j]
  exact (amp_other S u).trans (le_add_of_nonneg_right (wp S j).le)

theorem amp_pair (S : Model) (n i j : ℕ) (h : i < j) :
    amplitude S n i + weight S i * amplitude S n j ≤ 1 + weight S i := by
  by_cases e : n = i
  · subst n
    rw [amplitude_after h,mul_zero,add_zero]
    exact amp_bound _ _ _
  by_cases d : n = j
  · subst n
    have b := mul_le_mul_of_nonneg_left (amp_bound S j j) (wp S i).le
    by_cases a : S.start ≤ i
    · rw [amplitude_before a h]; linarith
    rw [show amplitude S j i = 0 by simp [amplitude,lt_of_not_ge a]]
    nlinarith [wo S i,wo S j,wp S i]
  exact add_le_add (amp_other S (Ne.symm e))
    (mul_le_of_le_one_right (wp S i).le (amp_other S (Ne.symm d)))

theorem peak_exists (S : Model) (j : ℕ) (f : Y S) :
    ∃ x : X S, ∀ i, block S i x = amplitude S j i • part S i f := by
  let y (i : ℕ) := amplitude S j i • f
  have b (i) : ‖y i‖ ≤ (1 + weight S j) * ‖f‖ := by
    unfold y
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (amp_nonneg S j i)]
    exact mul_le_mul_of_nonneg_right (amp_bound S j i) (norm_nonneg _)
  obtain ⟨z,_,d⟩ := assemble_parts S y b (by have := wp S j; positivity)
  have k (i) : part S i z = amplitude S j i • part S i f := by rw [d]; unfold y; rw [map_smul]
  have m : z ∈ carrier S := by
    refine ⟨fun i hi => by simp [k,amplitude,hi],?_⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop j] with i hi
    simp [k,amplitude_after hi]
  exact ⟨(⟨z,m⟩ : ↥(carrier S)),k⟩

def peak (S : Model) (j : ℕ) : Y S →ₗ[ℝ] X S where
  toFun f := (peak_exists S j f).choose
  map_add' f g := by
    apply block_ext
    intro i
    rw [map_add,(peak_exists S j (f+g)).choose_spec,(peak_exists S j f).choose_spec,
      (peak_exists S j g).choose_spec,map_add,smul_add]
  map_smul' a f := by
    apply block_ext
    intro i
    rw [map_smul,(peak_exists S j (a • f)).choose_spec,(peak_exists S j f).choose_spec,
      map_smul,smul_comm]
    rfl

theorem peak_at (S : Model) (j : ℕ) (f : Y S) (i) :
    block S i (peak S j f) = amplitude S j i • part S i f :=
  (peak_exists S j f).choose_spec i

theorem peak_bound (j : ℕ) (f : Y S) : ‖peak S j f‖ ≤ ‖f‖ := by
  rw [norm_pair]
  intro i k h
  simp only [peak_at,norm_smul,Real.norm_eq_abs,abs_of_nonneg (amp_nonneg _ _ _)]
  have a := mul_le_mul_of_nonneg_left (part_le i f) (amp_nonneg S j i)
  have b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (part_le k f)
    (amp_nonneg S j k)) (wp S i).le
  linarith [mul_le_mul_of_nonneg_right (amp_pair S j i k h) (norm_nonneg f)]

end
end InfiniteFamilies.Coordinate.OrderedPairs
