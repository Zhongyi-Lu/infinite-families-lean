import InfiniteFamilies.WorstDirections

/-! Finite block projections for an ordered two-block norm. Initial blocks may be discarded. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull

structure Model where
  F : Set (Finset ℕ)
  cover : FullCover F
  P : Partition
  independent : Independent F P
  live : ∀ i, (P.D i).Nonempty
  start : ℕ
  c : ℝ
  pos : 0 < c
  small : c < 1

abbrev Y (S : Model) := Dual.Star S.cover

def part (S : Model) (i : ℕ) : Y S →ₗ[ℝ] Y S := mask S.cover (S.P.D i)

variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

theorem part_le (i : ℕ) (x : Y S) : ‖part S i x‖ ≤ ‖x‖ := mask_le _ _

theorem part_agree (i) (x : Y S) : agrees (S.P.D i) (part S i x) x := by
  intro j hj
  unfold part
  rw [cf_mask]
  simp [cut,hj]

theorem part_eq {x y : Y S} : part S i x = part S i y ↔ agrees (S.P.D i) x y := by
  refine ⟨fun e j u => ?_,mask_eq⟩
  rw [← part_agree i x j u,e,part_agree i y j u]

theorem part_part (i j) (x : Y S) :
    part S i (part S j x) = if i = j then part S i x else 0 := by
  split_ifs with h
  · subst j; exact part_eq.mpr (part_agree _ _)
  rw [← (part S i).map_zero]
  apply part_eq.mpr
  intro k hk
  have v : k ∉ S.P.D j := fun u => h (unique k hk u)
  unfold part
  rw [cf_mask]
  simp [cut,v,cf]

theorem part_ext {x y : Y S} (h : ∀ i, part S i x = part S i y) : x = y := by
  apply cf_ext
  intro j
  obtain ⟨i,b⟩ := S.P.covers j
  exact part_eq.mp (h i) j b

theorem of_parts {x : Y S} (p : 0 ≤ t) (h : ∀ i, ‖part S i x‖ ≤ t) : ‖x‖ ≤ t := by
  rcases p.eq_or_lt with e|z
  · subst t
    have a : x = 0 := part_ext fun i => by rw [map_zero]; exact norm_le_zero_iff.mp (h i)
    simp [a]
  exact norm_from_blocks S.independent z fun i =>
    ⟨_,h i,fun j u => (part_agree i x j u).symm⟩

def weight (S : Model) (i : ℕ) := S.c / ((i:ℝ)+1)

theorem wp (S : Model) (i) : 0 < weight S i :=
  div_pos S.pos (by positivity)

theorem wc (S : Model) (i) : weight S i ≤ S.c :=
  div_le_self S.pos.le (by simp)

theorem wo (S : Model) (i) : weight S i < 1 := (wc S i).trans_lt S.small

theorem weight_zero (S : Model) : Tendsto (weight S) atTop (𝓝 0) :=
  (tendsto_const_nhds (x := S.c)).div_atTop (tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ))
    (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop)

def carrier (S : Model) : Submodule ℝ (Y S) where
  carrier := {x | (∀ i < S.start, part S i x = 0) ∧
    Tendsto (fun i => part S i x) atTop (𝓝 0)}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨h,u⟩ ⟨g,v⟩
    exact ⟨fun i b => by simp [h i b,g i b],by simpa using u.add v⟩
  smul_mem' := by
    rintro a x ⟨h,u⟩
    exact ⟨fun i b => by simp [h i b],by simpa using u.const_smul a⟩

def X (S : Model) := ↥(carrier S)

instance : AddCommGroup (X S) := inferInstanceAs (AddCommGroup ↥(carrier S))
instance : Module ℝ (X S) := inferInstanceAs (Module ℝ ↥(carrier S))

def view (S : Model) : X S →ₗ[ℝ] Y S := (carrier S).subtype

def block (S : Model) (i : ℕ) : X S →ₗ[ℝ] Y S := (part S i).comp (view S)

theorem before (x : X S) (h : i < S.start) : block S i x = 0 :=
  (x : ↥(carrier S)).property.1 i h

theorem vanishes (x : X S) : Tendsto (fun i => block S i x) atTop (𝓝 0) :=
  (x : ↥(carrier S)).property.2

theorem block_ext {x y : X S} (h : ∀ i, block S i x = block S i y) : x = y :=
  Subtype.ext (part_ext (S := S) (x := view S x) (y := view S y) h)

end
end InfiniteFamilies.Coordinate.OrderedPairs
