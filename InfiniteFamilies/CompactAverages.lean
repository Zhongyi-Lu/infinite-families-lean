import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.ContinuousMap.Compact

/-!
A bounded pointwise null sequence on a compact space admits finite
convex combinations with arbitrarily small uniform upper bound.
This is the compact averaging step in the spirit of Leonetti,
arXiv:2611.02266, Lemma 3.1. We use separation with the positive cone
and Riesz–Markov–Kakutani, requiring only positive functionals.
-/

namespace InfiniteFamilies.Coordinate
open MeasureTheory Topology Filter
open scoped Pointwise
variable {K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]

private theorem pos_vanish (L : C(K, ℝ) →L[ℝ] ℝ) (pos : Monotone L)
    (f : ℕ → C(K, ℝ)) (B : ℝ) (bd : ∀ n x, |f n x| ≤ B)
    (van : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 0)) :
    Tendsto (fun n => L (f n)) atTop (𝓝 0) := by
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let T : CompactlySupportedContinuousMap K ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun g => L g.toContinuousMap
      map_add' := fun a b => map_add L a.toContinuousMap b.toContinuousMap
      map_smul' := fun c g => map_smul L c g.toContinuousMap }
  let P : CompactlySupportedContinuousMap K ℝ →ₚ[ℝ] ℝ :=
    ⟨T,fun a b h => pos (show a.toContinuousMap ≤ b.toContinuousMap from h)⟩
  let μ := RealRMK.rieszMeasure P
  have eval (g : C(K, ℝ)) : (∫ x, g x ∂μ) = L g :=
    RealRMK.integral_rieszMeasure P ⟨g,HasCompactSupport.of_compactSpace _⟩
  have lim := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x => f n x) (f := fun _ => (0:ℝ)) (fun _ => B)
    (fun n => (f n).continuous.aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact bd _ _)
    (Eventually.of_forall van)
  simpa only [eval,integral_zero] using lim

theorem compact_averages (f : ℕ → C(K, ℝ)) (B : ℝ) (bd : ∀ n x, |f n x| ≤ B)
    (van : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 0)) {ε : ℝ} (pe : 0 < ε) :
    ∃ g ∈ convexHull ℝ (Set.range f), ∀ x, g x ≤ ε := by
  let S := convexHull ℝ (Set.range f)
  have cv : Convex ℝ S := convex_convexHull _ _
  have inside (n : ℕ) : f n ∈ S := subset_convexHull _ _ (Set.mem_range_self n)
  let U := S + Set.Ici (0 : C(K, ℝ))
  have cone : Convex ℝ (Set.Ici (0 : C(K, ℝ))) := by
    intro u hu v hv a b ha hb _ x
    exact add_nonneg (mul_nonneg ha (show 0 ≤ u x from hu x))
      (mul_nonneg hb (show 0 ≤ v x from hv x))
  have convex : Convex ℝ U := cv.add cone
  by_contra! bad
  have apart : Disjoint (Metric.ball 0 ε) U := by
    rw [Set.disjoint_left]
    rintro g hg ⟨h,hh,p,hp,rfl⟩
    obtain ⟨x,gt⟩ := bad h hh
    have le : h x ≤ (h+p) x := le_add_of_nonneg_right (show 0 ≤ p x from hp x)
    have b := (h+p).norm_coe_le_norm x
    rw [Real.norm_eq_abs] at b
    rw [Metric.mem_ball,dist_zero_right] at hg
    exact gt.not_ge (le.trans (((le_abs_self _).trans b).trans hg.le))
  obtain ⟨L,t,lt,ge⟩ := geometric_hahn_banach_open (convex_ball _ _) Metric.isOpen_ball convex apart
  have pt : 0 < t := by simpa using lt 0 (Metric.mem_ball_self pe)
  have lower (n) (p : C(K, ℝ)) (h : 0 ≤ p) : t ≤ L (f n) + L p := by
    rw [← map_add]
    exact ge _ ⟨_,inside n,p,h,rfl⟩
  have nonneg (p : C(K, ℝ)) (h : 0 ≤ p) : 0 ≤ L p := by
    by_contra! neg
    obtain ⟨k,hi⟩ := exists_nat_gt (L (f 0) / (-L p))
    have lo := lower 0 ((k:ℝ) • p) (fun x => mul_nonneg (Nat.cast_nonneg _) (show 0 ≤ p x from h x))
    rw [map_smul,smul_eq_mul] at lo
    linarith [(div_lt_iff₀ (neg_pos.mpr neg)).mp hi]
  have pos : Monotone L := by
    intro u v le
    have h := nonneg (v-u) fun x => sub_nonneg.mpr (le x)
    rwa [map_sub,sub_nonneg] at h
  have lim := pos_vanish L pos f B bd van
  exact pt.not_ge (ge_of_tendsto lim (Eventually.of_forall fun n =>
    by simpa using lower n 0 le_rfl))

end InfiniteFamilies.Coordinate
