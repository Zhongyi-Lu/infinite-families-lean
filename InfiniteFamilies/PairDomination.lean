import InfiniteFamilies.PairBoundaryGap
import Mathlib.Analysis.Convex.Cone.Extension

/-! Diagonal Hahn–Banach extension for two classes of norming tests. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x y e : V} {s : ℝ}

def splitTest (x : V) (g : V →ₗ[ℝ] ℝ) : V × V →ₗ[ℝ] ℝ :=
  if g x = 1 then g.comp (LinearMap.fst ℝ V V) else g.comp (LinearMap.snd ℝ V V)

theorem diagonal_extension {T : Set (V →ₗ[ℝ] ℝ)} (d : Norms T)
    (x : V) {f : V →L[ℝ] ℝ} (b : ‖f‖ ≤ 1) :
    ∃ F : V × V →ₗ[ℝ] ℝ, (∀ y, F (y,y) = f y) ∧
      ∀ y z : V, ∀ a : ℝ, (∀ g ∈ T, g x = 1 → g y ≤ a) →
        (∀ g ∈ T, g x ≠ 1 → g z ≤ a) → F (y,z) ≤ a := by
  have t : T.Nonempty := by
    by_contra! h
    have p := (d (0:V) (-1)).mpr (by simp [h])
    norm_num at p
  let vals (z : V × V) := (fun g => splitTest x g z) '' T
  let N (z) := sSup (vals z)
  have U (z : V × V) (r : ℝ) : N z ≤ r ↔ ∀ g ∈ T, splitTest x g z ≤ r := by
    have B : BddAbove (vals z) := by
      refine ⟨max ‖z.1‖ ‖z.2‖,?_⟩
      rintro _ ⟨g,m,rfl⟩
      change splitTest x g z ≤ _
      unfold splitTest
      split
      · exact ((d z.1 _).mp le_rfl g m).trans (le_max_left _ _)
      exact ((d z.2 _).mp le_rfl g m).trans (le_max_right _ _)
    exact ⟨fun w g m => (le_csSup B ⟨g,m,rfl⟩).trans w,
      fun w => csSup_le (t.image _) (by rintro _ ⟨g,m,rfl⟩; exact w g m)⟩
  have C (z) := (U z _).mp le_rfl
  have H (c : ℝ) (p : 0 < c) (z) : N (c • z) = c * N z := by
    apply le_antisymm
    · apply (U _ _).mpr
      intro g m
      rw [map_smul,smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (C z g m) p.le
    rw [mul_comm,← le_div_iff₀ p,U]
    intro g m
    rw [le_div_iff₀ p,mul_comm,← smul_eq_mul,← map_smul]
    exact C _ g m
  have A (y z) : N (y+z) ≤ N y + N z := by
    apply (U _ _).mpr
    intro g m
    rw [map_add]
    exact add_le_add (C y g m) (C z g m)
  let D := (LinearMap.id (R := ℝ) (M := V)).prod LinearMap.id
  let L := (f.toLinearMap.comp (LinearMap.fst ℝ V V)).toPMap (LinearMap.range D)
  have E (z : L.domain) : L z ≤ N z := by
    obtain ⟨z,h⟩ := z
    obtain ⟨y,rfl⟩ := h
    change f y ≤ N (y,y)
    refine (upper_eval b y).trans ((d y _).mpr ?_)
    intro g m
    by_cases w : g x = 1 <;> simpa [splitTest,w] using C (y,y) g m
  obtain ⟨F,h,k⟩ := exists_extension_of_le_sublinear L N H A E
  refine ⟨F,fun y => h ⟨D y,⟨y,rfl⟩⟩,?_⟩
  intro y z a q w
  apply (k _).trans
  apply (U _ _).mpr
  intro g m
  unfold splitTest
  split
  · exact q g m ‹_›
  exact w g m ‹_›

end
end InfiniteFamilies.Coordinate.OrderedPairs
