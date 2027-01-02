import InfiniteFamilies.ExhaustionDetector

/-! Nonpathological P-ideals use the limit of the supremum of the
tail masses, with the same family of measures for all subsets. -/

namespace InfiniteFamilies.Coordinate
open Finset Filter Topology
open scoped Classical
noncomputable section

open MeasureTheory
open scoped ENNReal

def ExhGauge (D : Set (Measure ℕ)) (A : Set ℕ) : Prop :=
  Tendsto (fun n : ℕ => gauge D (A \ ↑(range n))) atTop (𝓝 0)

def NonpathologicalP (I : Set (Set ℕ)) : Prop :=
  ∃ D : Set (Measure ℕ), (∀ i : ℕ, gauge D {i} < ∞) ∧
    ∀ A : Set ℕ, A ∈ I ↔ ExhGauge D A

theorem exh_gauge_rows (W : Set (ℕ → ℝ)) (A : Set ℕ) :
    ExhGauge (rowMeasure '' W) A ↔ ExhRows W A := by
  rw [ExhGauge,ENNReal.tendsto_nhds_zero]
  constructor
  · intro h ε pos
    obtain ⟨N,le⟩ := eventually_atTop.mp (h _ (ENNReal.ofReal_pos.mpr pos))
    refine ⟨N,fun s sub late w hw => ?_⟩
    have inc : (s : Set ℕ) ⊆ A \ ↑(range N) := fun i hi =>
      ⟨sub hi,fun b => (late i hi).not_gt (mem_range.mp b)⟩
    have a := gauge_le_iff.mp (le N le_rfl) _ ⟨w,hw,rfl⟩ s inc
    rwa [rowMeasure_finset,ENNReal.ofReal_le_ofReal_iff pos.le] at a
  · intro h ε pos
    obtain ⟨r,_,pr,lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp pos
    obtain ⟨N,ok⟩ := h _ (ENNReal.ofReal_pos.mp pr)
    refine eventually_atTop.mpr ⟨N,fun n hn => le_trans (gauge_le_iff.mpr ?_) lt.le⟩
    rintro _ ⟨w,hw,rfl⟩ s sub
    have late (i) (hi : i ∈ s) : N ≤ i := hn.trans (le_of_not_gt fun b =>
      (sub hi).2 (mem_range.mpr b))
    rw [rowMeasure_finset]
    exact ENNReal.ofReal_le_ofReal (ok s (fun _ hi => (sub hi).1) late w hw)

theorem rows_point_bound {W : Set (ℕ → ℝ)} (pt : PointFinite W) (i : ℕ) :
    gauge (rowMeasure '' W) {i} < ∞ := by
  obtain ⟨b,bd⟩ := pt i
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := b))
  refine iSup₂_le ?_
  rintro _ ⟨w,hw,rfl⟩
  rw [rowMeasure_singleton]
  exact ENNReal.ofReal_le_ofReal (bd w hw)

theorem gauge_to_rows (D : Set (Measure ℕ)) (pt : ∀ i : ℕ, gauge D {i} < ∞) :
    ∃ W, PointFinite W ∧ ∀ A, gauge (rowMeasure '' W) A = gauge D A := by
  let w (μ : Measure ℕ) (i : ℕ) := (μ {i}).toReal
  have le (μ) (h : μ ∈ D) (i : ℕ) : μ {i} ≤ gauge D {i} :=
    le_iSup₂ (f := fun μ _ => μ {i}) μ h
  have same (μ) (h : μ ∈ D) : rowMeasure (w μ) = μ := by
    apply Measure.ext_of_singleton
    intro i
    rw [rowMeasure_singleton,abs_of_nonneg (show 0 ≤ w μ i from ENNReal.toReal_nonneg)]
    exact ENNReal.ofReal_toReal ((le μ h i).trans_lt (pt i)).ne
  have all : rowMeasure '' (w '' D) = D := by
    ext μ
    constructor
    · rintro ⟨_,⟨ν,h,rfl⟩,rfl⟩
      rwa [same _ h]
    · exact fun h => ⟨w μ,⟨μ,h,rfl⟩,same _ h⟩
  refine ⟨w '' D,?_,fun A => by rw [all]⟩
  intro i
  refine ⟨(gauge D {i}).toReal,?_⟩
  rintro _ ⟨μ,h,rfl⟩
  rw [abs_of_nonneg (show 0 ≤ w μ i from ENNReal.toReal_nonneg)]
  exact ENNReal.toReal_mono (pt i).ne (le μ h i)

theorem nonpathologicalP_iff (I : Set (Set ℕ)) :
    NonpathologicalP I ↔ ∃ W, PointFinite W ∧ ∀ A, A ∈ I ↔ ExhRows W A := by
  constructor
  · rintro ⟨D,pt,eq⟩
    obtain ⟨W,b,ok⟩ := gauge_to_rows D pt
    refine ⟨W,b,fun A => ?_⟩
    rw [eq,← exh_gauge_rows]
    simp only [ExhGauge,ok]
  · rintro ⟨W,b,eq⟩
    exact ⟨_,rows_point_bound b,fun A => (eq A).trans (exh_gauge_rows W A).symm⟩

end
end InfiniteFamilies.Coordinate
