import InfiniteFamilies.SingleSupport
import InfiniteFamilies.BoundedTails
import InfiniteFamilies.DyadicRows

namespace InfiniteFamilies.Coordinate
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Crossing
open Density
variable {F : Set (Finset ℕ)} {w : ℕ → ℝ} {A : Set ℕ}

/-- The summable ideal on a single (absolute) weight sequence. -/
def series (w : ℕ → ℝ) : Set (Set ℕ) :=
  {A | Summable (A.indicator (fun i => |w i|))}

private theorem toSeries (h : FinWeights {w} A) : A ∈ series w := by
  obtain ⟨b,bd⟩ := h
  apply summable_of_sum_le (c := b)
  · intro x
    simp [Set.indicator]
    split <;> simp
  intro s
  have e := bd w (Set.mem_singleton _) (s.filter (· ∈ A)) (fun _ hx => (mem_filter.mp hx).2)
  simpa [mass,sum_filter,Set.indicator] using e

theorem single_iff (w : ℕ → ℝ) (A : Set ℕ) :
    ExhRows {w} A ↔ FinWeights {w} A := by
  have ofSeries : A ∈ series w → ExhRows {w} A := by
    intro h ε pe
    obtain ⟨d,hd⟩ := summable_iff_vanishing.mp h (Set.Iio ε) (Iio_mem_nhds pe)
    refine ⟨d.sup id + 1,?_⟩
    rintro s sub late v hv
    have ds : Disjoint s d := disjoint_left.mpr fun i hi h' =>
      (Nat.not_lt_of_ge (le_sup (f := id) h')) (late i hi)
    rw [Set.mem_singleton_iff.mp hv]
    have e : mass s w = ∑ i ∈ s, A.indicator (fun j => |w j|) i :=
      sum_congr rfl fun i hi => (Set.indicator_of_mem (sub hi) (fun j => |w j|)).symm
    rw [e]
    exact (Set.mem_Iio.mp (hd s ds)).le
  refine ⟨fun h => ?_,ofSeries ∘ toSeries⟩
  obtain ⟨N,a⟩ := h 1 zero_lt_one
  refine ⟨1 + mass (range N) w,?_⟩
  rintro v hv s sub
  rw [Set.mem_singleton_iff.mp hv,← mass_split s (range N)]
  exact add_le_add (a _ (fun _ hi => sub (mem_sdiff.mp hi).1)
    (fun _ hi => le_of_not_gt (fun b => (mem_sdiff.mp hi).2 (mem_range.mpr b)))
    _ (Set.mem_singleton _)) (mass_mono _ inter_subset_right)

theorem single_series (w : ℕ → ℝ) (A : Set ℕ) : ExhRows {w} A ↔ A ∈ series w := by
  constructor
  · exact fun h => toSeries ((single_iff w A).mp h)
  intro h
  apply (single_iff w A).mpr
  have nn (x) : 0 ≤ A.indicator (fun i => |w i|) x := by
    simp [Set.indicator]
    split <;> simp
  refine ⟨∑' i, A.indicator (fun j => |w j|) i,?_⟩
  intro v hv s sub
  rw [Set.mem_singleton_iff.mp hv]
  have e : mass s w = ∑ i ∈ s, A.indicator (fun j => |w j|) i :=
    sum_congr rfl fun i hi => (Set.indicator_of_mem (sub hi) (fun j => |w j|)).symm
  rw [e]
  exact Summable.sum_le_tsum _ (fun i _ => nn i) h

theorem series_rep (w : ℕ → ℝ) : ByNoCopy (series w) :=
  ByWeights.represent ⟨{w},fun i => ⟨|w i|,by simp⟩,fun A =>
    (single_series w A).symm.trans (single_iff w A)⟩

theorem closed_no_copy (hf : FullCover F) {a : Branch} (ha : a ∈ closure (plot F)) :
    ¬ HasCopy hf (bits a) := by
  rw [← contains_iff,← tight_iff hf]
  intro x b bd ε pe
  have hw : FinWeights {x} (bits a) := by
    refine ⟨b,?_⟩
    intro v hv s sub
    rw [Set.mem_singleton_iff.mp hv]
    exact bd _ ((plot_iff hf _).mp ha s sub) sub
  obtain ⟨N,h⟩ := (single_iff _ _).mpr hw ε pe
  exact ⟨range N,fun t _ sub dis => h t sub (fun _ hi =>
    le_of_not_gt (fun lt => disjoint_left.mp dis hi (mem_range.mpr lt))) _ (Set.mem_singleton _)⟩

end Crossing
end
end InfiniteFamilies.Coordinate
