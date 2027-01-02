import InfiniteFamilies.CoordinateComplete
import Mathlib.Analysis.Normed.Operator.Banach

/-!
The coordinate assertions about copies of c₀ are equivalent to the
existence of a closed subspace continuously linearly equivalent to
mathlib's real space of continuous maps on ℕ vanishing at infinity.
-/

namespace InfiniteFamilies.Coordinate
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {α : Type*} {F : Set (Finset α)} {H : Set α} {hf : FullCover F}

open scoped ZeroAtInfty

theorem null_iff {a : ℕ → ℝ} : NullSeq a ↔ Tendsto a (cocompact ℕ) (𝓝 0) := by
  rw [cocompact_eq_atTop,Metric.tendsto_atTop]
  constructor
  · intro h ε e
    obtain ⟨N,hN⟩ := h (ε/2) (half_pos e)
    exact ⟨N,fun n hn => by rw [Real.dist_eq,sub_zero]; exact (hN n hn).trans_lt (half_lt_self e)⟩
  · intro h ε e
    obtain ⟨N,hN⟩ := h ε e
    exact ⟨N,fun n hn => by simpa [Real.dist_eq] using (hN n hn).le⟩

theorem null_c0 (a : C₀(ℕ, ℝ)) : NullSeq a := null_iff.mpr a.zero_at_infty'

def bundle {a : ℕ → ℝ} (ha : NullSeq a) : C₀(ℕ, ℝ) :=
  ⟨⟨a,continuous_of_discreteTopology⟩,null_iff.mp ha⟩

theorem c0_bound (a : C₀(ℕ, ℝ)) (b : ℝ) : ‖a‖ ≤ b ↔ SupLE a b := by
  constructor
  · intro h i
    rw [← Real.norm_eq_abs]
    exact (a.toBCF.norm_coe_le_norm i).trans h
  · intro h
    exact (BoundedContinuousFunction.norm_le (f := a.toBCF)
      ((abs_nonneg _).trans (h 0))).mpr fun i => by rw [Real.norm_eq_abs]; exact h i

variable [Nonempty α] {C : ℝ} {T : (ℕ → ℝ) → α → ℝ}

def Embeds.map (h : Embeds F H C T) (hf : FullCover F) :
    C₀(ℕ, ℝ) →L[ℝ] Space hf H :=
  let L : C₀(ℕ, ℝ) →ₗ[ℝ] Space hf H :=
    { toFun := fun a => Space.make hf (h.2.1 _ (null_c0 a))
      map_add' := fun a b => Space.ext (h.1.1 _ _ (null_c0 a) (null_c0 b))
      map_smul' := fun c a => Space.ext (h.1.2 c _ (null_c0 a)) }
  L.mkContinuous C fun a => (Space.norm_le_iff _ _).mpr
    (h.2.2.1 _ (null_c0 a) _ ((c0_bound a _).mp le_rfl))

theorem Embeds.lower (h : Embeds F H C T) (hf : FullCover F) (a : C₀(ℕ, ℝ)) :
    ‖a‖ ≤ ‖h.map hf a‖ :=
  (c0_bound _ _).mpr (h.2.2.2 _ (null_c0 a) _ (h.map hf a).below)

theorem Embeds.upper (h : Embeds F H C T) (hf : FullCover F) (hc : 0 ≤ C) :
    ‖h.map hf‖ ≤ C :=
  (h.map hf).opNorm_le_bound hc fun a => (Space.norm_le_iff _ _).mpr
    (h.2.2.1 _ (null_c0 a) _ ((c0_bound a _).mp le_rfl))

def HasCopy (hf : FullCover F) (H : Set α) : Prop :=
  ∃ Y : Submodule ℝ (Space hf H), IsClosed (Y : Set (Space hf H)) ∧
    Nonempty (C₀(ℕ, ℝ) ≃L[ℝ] Y)

theorem contains_iff (hf : FullCover F) (H : Set α) : ContainsC0 F H ↔ HasCopy hf H := by
  constructor
  · rintro ⟨_,_,T,h⟩
    have a : AntilipschitzWith 1 (h.map hf) :=
      (h.map hf).antilipschitz_of_bound fun x => by simpa using h.lower hf x
    have closed := a.isClosed_range (h.map hf).uniformContinuous
    exact ⟨LinearMap.range (h.map hf).toLinearMap,closed,
      ⟨ContinuousLinearMap.equivRange (f := h.map hf) a.injective closed⟩⟩
  · rintro ⟨Y,_,⟨e⟩⟩
    let D := ‖e.symm.toContinuousLinearMap‖+1
    have pos : 0 < D := by unfold D; positivity
    let U := D • (Y.subtypeL.comp e.toContinuousLinearMap)
    have lower (a : C₀(ℕ, ℝ)) : ‖a‖ ≤ ‖U a‖ := by
      change ‖a‖ ≤ ‖D • ((e a : Y) : Space hf H)‖
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos]
      have h := e.symm.toContinuousLinearMap.le_opNorm (e a)
      change ‖e.symm (e a)‖ ≤ _ at h
      rw [e.symm_apply_apply] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by unfold D; linarith) (norm_nonneg _))
    let T (a : ℕ → ℝ) := if ha : NullSeq a then (U (bundle ha)).val else 0
    have act (a : C₀(ℕ, ℝ)) : T a = (U a).val := by
      unfold T
      rw [dite_eq_left (null_c0 a)]
      rfl
    refine ⟨‖U‖+1,by positivity,T,⟨?_,?_⟩,?_,?_,?_⟩
    · intro a b ha hb i
      change T ⇑(bundle ha + bundle hb) i = T ⇑(bundle ha) i + T ⇑(bundle hb) i
      rw [act,act,act,map_add]
      rfl
    · intro c a ha i
      change T ⇑(c • bundle ha) i = c * T ⇑(bundle ha) i
      rw [act,act,map_smul]
      rfl
    · intro a ha
      rw [show T a = _ from act (bundle ha)]
      exact (U _).valid
    · intro a ha b le
      rw [show T a = _ from act (bundle ha),← Space.norm_le_iff]
      exact (U.le_opNorm _).trans (mul_le_mul (by linarith)
        ((c0_bound (bundle ha) b).mpr le) (norm_nonneg _) (by positivity))
    · intro a ha b bd
      rw [show T a = _ from act (bundle ha),← Space.norm_le_iff] at bd
      exact (c0_bound (bundle ha) b).mp ((lower _).trans bd)

end
end InfiniteFamilies.Coordinate
