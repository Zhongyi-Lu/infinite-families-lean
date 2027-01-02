import InfiniteFamilies.PairSphereContinuity
import Mathlib.Analysis.LocallyConvex.WeakSpace

/-! Every subset of the extreme set is weakly closed, despite the failure of radial continuity. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

theorem weak_block {x : WeakSpace ℝ (X S)} (i : ℕ)
    (h : ‖block S i ((toWeakSpace ℝ (X S)).symm x)‖ < r) :
    ∀ᶠ y in 𝓝 x, ‖block S i ((toWeakSpace ℝ (X S)).symm y)‖ < r := by
  obtain ⟨T,d,b,m⟩ := block_normers S i
  let B := (block S i).mkContinuous (1+weight S i) (fun z => by
    rw [mul_comm]; exact first_bound z i)
  have g (f : Y S →L[ℝ] ℝ) (p : f ∈ T) :
      ∀ᶠ y in 𝓝 x, f (block S i ((toWeakSpace ℝ (X S)).symm y)) < r := by
    have c : Continuous (fun y => f (block S i ((toWeakSpace ℝ (X S)).symm y))) :=
      LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ (X S)) (f.comp B)
    exact (c.tendsto x).eventually (gt_mem_nhds ((upper_eval (b _ p) _).trans_lt h))
  filter_upwards [(eventually_all_finite d).mpr g] with y v
  obtain ⟨f,l,e⟩ := m ((toWeakSpace ℝ (X S)).symm y)
  exact e ▸ v f l

theorem weak_closed {E : Set (X S)} (v : E ⊆ atoms (X S)) :
    IsClosed (toWeakSpace ℝ (X S) '' E) := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x h
  let z := (toWeakSpace ℝ (X S)).symm x
  have u : ‖(0:Y S)‖ < 1-S.c := by simpa using sub_pos.mpr S.small
  obtain ⟨i,l,p⟩ := ((eventually_ge_atTop S.start).and
    ((vanishes z).norm.eventually (gt_mem_nhds u))).exists
  let A := E ∩ ⋃ j ∈ Set.Iic i, layer S j
  have d : A.Finite := ((Set.finite_Iic i).biUnion
    (fun j _ => layer_finite S j)).subset Set.inter_subset_right
  have b : x ∉ toWeakSpace ℝ (X S) '' A :=
    fun k => h (Set.image_mono Set.inter_subset_left k)
  filter_upwards [weak_block (x := x) i (r := 1-S.c) p,
    (d.image (toWeakSpace ℝ (X S))).isClosed.isOpen_compl.mem_nhds b] with y a m
  rintro ⟨w,g,rfl⟩
  obtain ⟨n,r,f,t,e⟩ := atom_iff.mp (v g)
  rcases le_or_gt n i with j|j
  · have k : w ∈ layer S n := by rw [layer,ite_eq_left r]; exact ⟨f,t,e⟩
    exact m ⟨w,⟨g,Set.mem_iUnion₂.mpr ⟨n,j,k⟩⟩,rfl⟩
  rw [LinearEquiv.symm_apply_apply,← e,peak_norm t,amplitude_before l j] at a
  linarith [(mul_le_of_le_one_right (wp S i).le (wo S n).le).trans (wc S i)]

end
end InfiniteFamilies.Coordinate.OrderedPairs
