import InfiniteFamilies.NoCopy
import Mathlib.Data.Finset.Powerset

/-!
A Schreier construction for a supremum of measures. The ideal
consists of sets on which every finite partial sum of every weight
has a common bound. We allow the singleton bounds to depend on the point.
-/

namespace InfiniteFamilies.Coordinate
open Finset
open scoped Classical
noncomputable section

variable {W : Set (ℕ → ℝ)} {H : Set ℕ} {δ b : ℝ}

def PointFinite (W : Set (ℕ → ℝ)) : Prop :=
  ∀ i, ∃ b : ℝ, ∀ w ∈ W, |w i| ≤ b

def FinWeights (W : Set (ℕ → ℝ)) (H : Set ℕ) : Prop :=
  ∃ b : ℝ, ∀ w ∈ W, ∀ s : Finset ℕ, (s : Set ℕ) ⊆ H → mass s w ≤ b

/-- Delete the pivot before measuring, even when its weight is very large. -/
def weightedFaces (W : Set (ℕ → ℝ)) : Set (Finset ℕ) :=
  {s | ∀ i ∈ s, ∀ w ∈ W, mass (s.erase i) w ≤ (i:ℝ)+1}

theorem weighted_full (W : Set (ℕ → ℝ)) : FullCover (weightedFaces W) := by
  constructor
  · intro i j hj w _
    obtain rfl := mem_singleton.mp hj
    simp [mass]
    positivity
  intro s hs t sub i hi w hw
  exact (mass_mono w (erase_subset_erase i sub)).trans (hs i (sub hi) w hw)

theorem no_copy_of_fin (h : FinWeights W H) : ¬ ContainsC0 (weightedFaces W) H := by
  obtain ⟨b,small⟩ := h
  obtain ⟨N,hi⟩ := exists_nat_gt b
  rintro ⟨C,_,T,emb⟩
  apply no_total_bound (B := C + N*C) emb
  intro a box nul s
  have norm := emb.2.2.1 a nul 1 box
  rw [mul_one] at norm
  have e : mass (s ∩ range N) (T a) ≤ (N:ℝ)*C := by
    refine (mass_mono _ inter_subset_right).trans ?_
    have le (i : ℕ) : |T a i| ≤ C := by
      simpa [mass] using norm _ ((weighted_full W).1 i)
    simpa using mass_le_card (s := range N) (fun i _ => le i)
  let t := (s \ range N).filter (· ∈ H)
  have eq : mass t (T a) = mass (s \ range N) (T a) := by
    refine sum_subset (filter_subset _ _) fun i hi out => ?_
    have ni : i ∉ H := fun h => out (mem_filter.mpr ⟨hi,h⟩)
    simp [(emb.2.1 _ nul).1 i ni]
  have face : t ∈ weightedFaces W := by
    intro i ht w hw
    have ge : N ≤ i := le_of_not_gt fun h =>
      (mem_sdiff.mp (mem_filter.mp ht).1).2 (mem_range.mpr h)
    have sub : (↑(t.erase i) : Set ℕ) ⊆ H :=
      fun _ hj => (mem_filter.mp (mem_of_mem_erase hj)).2
    have bd : (N:ℝ) ≤ i := by exact_mod_cast ge
    exact (small _ hw _ sub).trans (by linarith)
  rw [← mass_split s (range N),← eq]
  exact add_le_add (norm _ face) e

theorem PointFinite.prefix_bound (pt : PointFinite W) (n : ℕ) :
    ∃ B, ∀ w ∈ W, mass (range n) w ≤ B := by
  choose b bound using pt
  exact ⟨∑ i ∈ range n, b i,fun w hw => sum_le_sum (fun i _ => bound i w hw)⟩

/-- The first finite set exceeding a threshold is a face whenever
it is sufficiently far out. This works for arbitrary unequal weights. -/
theorem large_face (pt : PointFinite W) (big : ¬ FinWeights W H) (n : ℕ) :
    ∃ s : Finset ℕ, (s : Set ℕ) ⊆ H ∧ (∀ i ∈ s, n ≤ i) ∧ s ∈ weightedFaces W ∧
      ∃ w ∈ W, (n:ℝ) < mass s w := by
  obtain ⟨B,bd⟩ := pt.prefix_bound n
  unfold FinWeights at big
  push Not at big
  obtain ⟨w,hw,s,sub,hi⟩ := big (n+B)
  let t := s \ range n
  have gt : (n:ℝ) < mass t w := by
    have le := (mass_mono w (inter_subset_right (s₁ := s) (s₂ := range n))).trans (bd w hw)
    unfold t
    linarith [mass_split s (range n) w]
  let large (u : Finset ℕ) := ∃ w ∈ W, (n:ℝ) < mass u w
  let P := t.powerset.filter large
  have ne : P.Nonempty := ⟨t,mem_filter.mpr ⟨mem_powerset.mpr le_rfl,w,hw,gt⟩⟩
  obtain ⟨u,hu,lo⟩ := exists_min_image P card ne
  obtain ⟨u',ok⟩ := mem_filter.mp hu
  have inc := mem_powerset.mp u'
  have late (i) (h : i ∈ u) : n ≤ i := le_of_not_gt fun l =>
    (mem_sdiff.mp (inc h)).2 (mem_range.mpr l)
  refine ⟨u,fun _ hi => sub (mem_sdiff.mp (inc hi) |>.1),late,?_,ok⟩
  intro i hi v hv
  have le : (n:ℝ) ≤ i := by exact_mod_cast late i hi
  by_contra! bad
  exact (card_erase_lt_of_mem hi).not_ge (lo _
    (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans inc),v,hv,by linarith⟩))

end
end InfiniteFamilies.Coordinate
