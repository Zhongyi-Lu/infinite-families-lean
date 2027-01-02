import InfiniteFamilies.PairUpper
import Mathlib.Basic.Denumerable

/-! Enumerate the coordinates of the retained blocks and read their coefficients as null sequences. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

abbrev Active (S : Model) := {i : ℕ // S.start ≤ slot S.P i}

theorem active_infinite (S : Model) : Infinite (Active S) := by
  choose f h using fun i => S.live (S.start + i)
  let g : ℕ → Active S := fun i => ⟨f i,by rw [slot_eq (h i)]; omega⟩
  apply Infinite.of_injective g
  intro i j e
  have a : f i = f j := congrArg Subtype.val e
  have u := congrArg (slot S.P) a
  rw [slot_eq (h i),slot_eq (h j)] at u
  omega

def labels (S : Model) : ℕ ≃ Active S :=
  let _ := active_infinite S
  Classical.choice inferInstance

def label (S : Model) (n : ℕ) := (labels S n).val

theorem label_live (S : Model) (n : ℕ) : S.start ≤ slot S.P (label S n) :=
  (labels S n).property

theorem label_onto (h : S.start ≤ slot S.P i) : ∃ n, label S n = i := by
  obtain ⟨n,t⟩ := (labels S).surjective ⟨i,h⟩
  exact ⟨n,congrArg Subtype.val t⟩

theorem slot_limit (S : Model) : Tendsto (slot S.P) atTop atTop := by
  rw [tendsto_atTop]
  intro n
  let k := (front S.P n).sup id
  filter_upwards [eventually_gt_atTop k] with i h
  by_contra! u
  exact h.not_ge (le_sup (f := id) ((front_mem (in_slot S.P i)).mpr u))

theorem label_limit (S : Model) : Tendsto (label S) atTop atTop := by
  have m : Function.Injective (label S) :=
    fun _ _ e => (labels S).injective (Subtype.ext e)
  exact m.nat_tendsto_atTop

theorem inactive (x : X S) (m : slot S.P i < S.start) :
    cf (view S x) i = 0 := by
  have e : part S (slot S.P i) (view S x) = 0 := before x m
  rw [← part_agree _ _ i (in_slot S.P i),e]
  rfl

theorem coeff_limit (x : X S) : Tendsto (cf (view S x)) atTop (𝓝 0) := by
  have b := ((vanishes x).norm.comp (slot_limit S))
  rw [norm_zero] at b
  apply squeeze_zero_norm (fun i => ?_) b
  rw [Real.norm_eq_abs,← part_agree _ _ i (in_slot S.P i)]
  exact cf_le _ _

def readSeq (x : X S) : Sequences :=
  SequenceHull.pack (α := ‖view S x‖) (fun i => cf (view S x) (label S i))
    (fun i => by rw [Real.norm_eq_abs]; exact cf_le _ _)

def encode (S : Model) : X S →ₗ[ℝ] nulls where
  toFun x := ⟨readSeq x,mem_nulls.mpr ((coeff_limit x).comp (label_limit S))⟩
  map_add' x y := by
    apply Subtype.ext
    apply lp.ext
    funext i
    rfl
  map_smul' a x := by
    apply Subtype.ext
    apply lp.ext
    funext i
    rfl

theorem encode_at (x : X S) (i) :
    (encode S x).val i = cf (view S x) (label S i) := rfl

theorem encode_le (x : X S) : ‖encode S x‖ ≤ (1+S.c)*‖x‖ := by
  rw [mul_comm]
  refine le_trans ?_ (view_bound x)
  change ‖(encode S x).val‖ ≤ _
  apply lp.norm_le_of_forall_le (norm_nonneg _)
  intro i
  rw [encode_at,Real.norm_eq_abs]
  exact cf_le _ _

theorem encode_injective (S : Model) : Function.Injective (encode S) := by
  intro x y e
  apply (show Function.Injective (view S) from fun _ _ h => Subtype.ext h)
  apply cf_ext
  intro i
  rcases lt_or_ge (slot S.P i) S.start with h|h
  · rw [inactive x h,inactive y h]
  obtain ⟨n,rfl⟩ := label_onto h
  rw [← encode_at,← encode_at,e]

end
end InfiniteFamilies.Coordinate.OrderedPairs
