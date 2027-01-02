import InfiniteFamilies.ColumnMatrix
import InfiniteFamilies.IdealClassification

/-! Block submeasures given by suprema of finite weights. Neither
successive supports nor simultaneous attainment of the suprema is needed. -/

namespace InfiniteFamilies.Coordinate.Density
open Finset
open scoped Classical
noncomputable section

variable {D : ℕ → Finset ℕ} {W : ℕ → Set (ℕ → ℝ)} {A : Set ℕ}

def loss (j : ℕ) : ℝ := 1 / (((j:ℝ)+1)*(j+2))

theorem loss_pos (j : ℕ) : 0 < loss j := by unfold loss; positivity

def Apart (D : ℕ → Finset ℕ) : Prop :=
  ∀ i j, i ≠ j → Disjoint (D i) (D j)

def Small (D : ℕ → Finset ℕ) (W : ℕ → Set (ℕ → ℝ)) (A : Set ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ w ∈ W n, mass ((D n).filter (· ∈ A)) w ≤ ε

def tests (D : ℕ → Finset ℕ) (W : ℕ → Set (ℕ → ℝ)) : Set (Finset ℕ) :=
  {s | ∀ i j : ℕ, i < j → (s ∩ D i).Nonempty → ∀ w ∈ W j, mass (s ∩ D j) w ≤ loss i}

theorem oneBlock (hd : Apart D) {i : ℕ} {s : Finset ℕ} (hs : s ⊆ D i) :
    s ∈ tests D W := by
  intro j k lt hit w _
  obtain ⟨x,hx⟩ := hit
  obtain ⟨a,b⟩ := mem_inter.mp hx
  have eq : i = j := by
    by_contra h
    exact disjoint_left.mp (hd i j h) (hs a) b
  subst i
  rw [disjoint_iff_inter_eq_empty.mp ((hd j k lt.ne).mono_left hs)]
  simpa [mass] using (loss_pos j).le

theorem full (hd : Apart D) (W : ℕ → Set (ℕ → ℝ)) : FullCover (tests D W) := by
  constructor
  · intro x i j lt hit w hw
    obtain ⟨y,hy⟩ := id hit
    obtain ⟨a,b⟩ := mem_inter.mp hy
    rw [mem_singleton.mp a] at b
    exact oneBlock hd (singleton_subset_iff.mpr b) i j lt hit w hw
  · exact fun s hs t sub i j lt hit w hw =>
      (mass_mono _ (inter_subset_inter_right sub)).trans
        (hs i j lt (hit.mono (inter_subset_inter_right sub)) w hw)

theorem past (hd : Apart D) (s : Finset ℕ) :
    ∃ N : ℕ, ∀ i ≥ N, Disjoint s (D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨N,h⟩ := ih
    by_cases e : ∃ i, a ∈ D i
    · obtain ⟨j,hj⟩ := e
      refine ⟨max N (j+1),fun i hi => disjoint_insert_left.mpr ⟨?_,h _ ((le_max_left _ _).trans hi)⟩⟩
      exact disjoint_left.mp (hd j i (by omega)) hj
    · exact ⟨N,fun i hi => disjoint_insert_left.mpr ⟨fun ha => e ⟨i,ha⟩,h i hi⟩⟩

theorem join_late (hd : Apart D) (small : Small D W A)
    {s : Finset ℕ} (hs : s ∈ tests D W) :
    ∃ K : ℕ, ∀ t ∈ tests D W, (t : Set ℕ) ⊆ A → (∀ x ∈ t, K ≤ x) → s ∪ t ∈ tests D W := by
  obtain ⟨N,old⟩ := past hd s
  obtain ⟨L,le⟩ := small (loss N) (loss_pos _)
  let R := max N L
  let d := (range R).biUnion D
  refine ⟨d.sup id + 1,fun t ht sub late => ?_⟩
  have early (j) (hj : j < R) : Disjoint t (D j) := by
    refine disjoint_left.mpr fun x hx b => ?_
    have mem : x ∈ d := mem_biUnion.mpr ⟨j,mem_range.mpr hj,b⟩
    exact (Nat.not_succ_le_self _) ((late x hx).trans (le_sup (f := id) mem))
  intro i j lt hit w hw
  rw [union_inter_distrib_right] at hit ⊢
  by_cases bj : j < R
  · rw [disjoint_iff_inter_eq_empty.mp (early i (lt.trans bj)),union_empty] at hit
    rw [disjoint_iff_inter_eq_empty.mp (early j bj),union_empty]
    exact hs i j lt hit w hw
  rw [disjoint_iff_inter_eq_empty.mp (old j (by unfold R at bj; omega)),empty_union]
  have side : (s ∩ D i).Nonempty ∨ (t ∩ D i).Nonempty := by
    obtain ⟨x,hx⟩ := hit
    exact (mem_union.mp hx).imp (fun h => ⟨x,h⟩) (fun h => ⟨x,h⟩)
  rcases side with h | h
  · have low : i < N := by
      by_contra! bad
      rw [disjoint_iff_inter_eq_empty.mp (old _ bad)] at h
      exact not_nonempty_empty h
    have bound : loss N ≤ loss i := by
      unfold loss
      have le' : (i:ℝ) ≤ N := by exact_mod_cast low.le
      apply one_div_le_one_div_of_le (by positivity)
      gcongr
    apply le_trans _ ((le j (by unfold R at bj; omega) w hw).trans bound)
    exact mass_mono _ fun x hx => mem_filter.mpr
      ⟨(mem_inter.mp hx).2,sub (mem_inter.mp hx).1⟩
  · exact ht i j lt h w hw

end
end InfiniteFamilies.Coordinate.Density
