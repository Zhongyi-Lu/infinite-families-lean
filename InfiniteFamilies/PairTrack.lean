import InfiniteFamilies.PairCoefficient

/-! A segment in the unit sphere from a three-block point to the middle peak. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

structure Track (S : Model) where
  i : ℕ
  j : ℕ
  k : ℕ
  first : i = S.start
  second : j = i+1
  third : k = j+1
  f : Y S
  ext : f ∈ extremes S.cover
  v : X S
  base : ‖v‖ ≤ 1
  head : ∀ l, i ≤ l → l ≤ k → block S l v = part S l f
  tail : ∀ l, k < l → block S l v = 0

theorem track_exists (S : Model) : Nonempty (Track S) := by
  obtain ⟨f,h⟩ := has_extreme S
  let g := fun l => if S.start ≤ l ∧ l ≤ S.start+2 then f else 0
  have b (l) : ‖g l‖ ≤ 1 := by
    unfold g
    split
    · simpa [Metric.mem_closedBall] using h.1
    · simp
  obtain ⟨y,r,w⟩ := assemble_parts S g b zero_le_one
  have a (l) (m : S.start+2 < l) : part S l y = 0 := by simp [w l,g,m.not_ge]
  have d : y ∈ carrier S := by
    refine ⟨fun l m => by simp [w l,g,m.not_ge],tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_gt_atTop (S.start+2)] with l m
    exact (a l m).symm
  let v : X S := (⟨y,d⟩ : ↥(carrier S))
  refine ⟨⟨S.start,S.start+1,S.start+2,rfl,rfl,rfl,f,h,v,(norm_view v).trans r,?_,a⟩⟩
  intro l c e
  change part S l y = _
  simp [w l,g,c,e]

namespace Track

variable (D : Track S)

theorem ij : D.i < D.j := by rw [D.second]; omega
theorem jk : D.j < D.k := by rw [D.third]; omega
theorem si : S.start ≤ D.i := D.first.ge
theorem sj : S.start ≤ D.j := D.si.trans D.ij.le
theorem sk : S.start ≤ D.k := D.sj.trans D.jk.le
theorem trich (l) (p : D.i ≤ l) (q : l ≤ D.k) : l = D.i ∨ l = D.j ∨ l = D.k := by
  have := D.second
  have := D.third
  omega

abbrev da := weight S D.i
abbrev db := weight S D.j
abbrev dc := weight S D.k

def tip := peak S D.j D.f
def point (t : ℝ) := t • D.tip + (1-t) • D.v

theorem atom : D.tip ∈ atoms (X S) := peak_extreme D.ext D.sj

theorem unit (p : 0 ≤ t) (q : t ≤ 1) : ‖D.point t‖ ≤ 1 :=
  by
  rw [← dist_zero_right,← Metric.mem_closedBall]
  exact convex_closedBall _ _ D.atom.1 (by simpa [Metric.mem_closedBall] using D.base)
    p (sub_nonneg.mpr q) (by ring)

theorem norm_head (p : 0 ≤ t) (q : t ≤ 1) (l) (a : D.i ≤ l) (b : l ≤ D.k) :
    ‖block S l (D.point t)‖ = t * amplitude S D.j l + (1-t) := by
  unfold point tip
  rw [map_add,map_smul,map_smul,D.head l a b,peak_at,smul_smul,← add_smul,norm_smul,
    component_one D.ext,Real.norm_eq_abs,abs_of_nonneg
      (add_nonneg (mul_nonneg p (amp_nonneg _ _ _)) (sub_nonneg.mpr q)),mul_one]

theorem at_i (p : 0 ≤ t) (q : t ≤ 1) :
    ‖block S D.i (D.point t)‖ = 1-t*D.da*D.db := by
  rw [D.norm_head p q _ le_rfl (D.ij.trans D.jk).le,amplitude_before D.si D.ij]
  unfold da db
  ring

theorem at_j (p : 0 ≤ t) (q : t ≤ 1) :
    ‖block S D.j (D.point t)‖ = 1+t*D.db := by
  rw [D.norm_head p q _ D.ij.le D.jk.le,amplitude_top D.sj]
  unfold db
  ring

theorem at_k (p : 0 ≤ t) (q : t ≤ 1) :
    ‖block S D.k (D.point t)‖ = 1-t := by
  rw [D.norm_head p q _ (D.ij.trans D.jk).le le_rfl,amplitude_after D.jk,mul_zero,zero_add]

theorem beyond (t : ℝ) (l : D.k < n) : block S n (D.point t) = 0 := by
  simp [point,tip,D.tail _ l,peak_at,amplitude_after (D.jk.trans l)]

theorem tight_ij (p : 0 ≤ t) (q : t ≤ 1) : tight (D.point t) D.i D.j := by
  unfold tight
  rw [D.at_i p q,D.at_j p q]
  unfold da db
  ring

theorem tight_jk (p : 0 ≤ t) (q : t ≤ 1) : tight (D.point t) D.j D.k := by
  unfold tight
  rw [D.at_j p q,D.at_k p q]
  unfold db
  ring

theorem sphere (p : 0 ≤ t) (q : t ≤ 1) : ‖D.point t‖ = 1 := by
  obtain ⟨F,u,v,_⟩ := pair_support D.ij (D.tight_ij p q)
  exact le_antisymm (D.unit p q) (v.ge.trans (upper_eval u _))

theorem no_series (p : 0 ≤ t) (q : t < 1) : ¬ ExtremeSeries (D.point t) := by
  intro m
  have h := D.at_k p q.le
  rw [series_zero m D.ij D.jk (D.tight_ij p q.le),norm_zero] at h
  linarith

end Track

end
end InfiniteFamilies.Coordinate.OrderedPairs
