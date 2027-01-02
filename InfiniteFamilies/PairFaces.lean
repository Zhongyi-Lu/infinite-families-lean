import InfiniteFamilies.PairPeak

/-! An active peak determines all admissible radii. Its saturated part is a singleton in any fixed direction of an extreme block. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

variable {x y z : X S} {f : Y S}

theorem component_one (m : f ∈ extremes S.cover) (i : ℕ) :
    ‖part S i f‖ = 1 := by
  have b : ‖f‖ ≤ 1 := by simpa [Metric.mem_closedBall] using m.1
  refine le_antisymm ((part_le i f).trans b) ?_
  obtain ⟨v,⟨u,d,_,l,h⟩,e⟩ := extreme_vertex S.independent m i
  obtain ⟨j,p⟩ := S.live i
  have ne : u.Nonempty := by
    by_contra! a
    have g := l {j} (singleton_subset_iff.mpr p) (S.cover.1 j) (by simp [a])
    simp [a] at g
  obtain ⟨k,t⟩ := ne
  have q := cf_le (part S i f) k
  rwa [part_agree i f k (d t),e k (d t),h k,ite_eq_left t] at q

def swap (i : ℕ) (f g : Y S) : Y S := f - part S i f + part S i g

theorem swap_same (i : ℕ) (f g : Y S) :
    part S i (swap i f g) = part S i g := by
  simp [swap,part_part]

theorem swap_other (h : k ≠ i) (f g : Y S) : part S k (swap i f g) = part S k f := by
  simp [swap,part_part,h]

theorem swap_bound {g : Y S} (b : ‖f‖ ≤ 1) (d : ‖g‖ ≤ 1) (i : ℕ) :
    swap i f g ∈ Metric.closedBall 0 1 := by
  rw [Metric.mem_closedBall,dist_zero_right]
  apply of_parts zero_le_one
  intro k
  by_cases e : k = i
  · subst k; rw [swap_same]; exact (part_le i g).trans d
  rw [swap_other e]
  exact (part_le k f).trans b

theorem component_endpoint (m : f ∈ extremes S.cover) (p : 0 < a) (q : 0 < b)
    (s : a+b = 1) {u v : Y S} (l : ‖u‖ ≤ r) (w : ‖v‖ ≤ r) (hr : 0 ≤ r)
    (d : a • part S i u + b • part S i v = r • part S i f) :
    part S i u = r • part S i f := by
  rcases hr.eq_or_lt with e|h
  · subst r; simp [norm_le_zero_iff.mp l]
  have z : ‖f‖ ≤ 1 := by simpa [Metric.mem_closedBall] using m.1
  have lu : ‖r⁻¹ • u‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos h,inv_mul_le_iff₀ h,mul_one]; exact l
  have lv : ‖r⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos h,inv_mul_le_iff₀ h,mul_one]; exact w
  have t : a • swap i f (r⁻¹ • u) + b • swap i f (r⁻¹ • v) = f := by
    apply part_ext
    intro k
    rw [map_add,map_smul,map_smul]
    by_cases j : k = i
    · subst k
      rw [swap_same,swap_same,map_smul,map_smul,smul_comm a,smul_comm b,← smul_add,d,
        inv_smul_smul₀ h.ne']
    rw [swap_other j,swap_other j,← add_smul,s,one_smul]
  have e := ((mem_extremePoints.mp m).2 _ (swap_bound z lu i) _ (swap_bound z lv i)
    ⟨a,b,p,q,s,t⟩).1
  have c := congrArg (part S i) e
  rwa [swap_same,map_smul,inv_smul_eq_iff₀ h.ne'] at c

theorem peaked (m : ‖x‖ ≤ 1) (top : ‖block S j x‖ = 1 + weight S j) (i) :
    ‖block S i x‖ ≤ amplitude S j i := by
  by_cases g : i < S.start
  · rw [before x g,norm_zero]; exact amp_nonneg _ _ _
  rcases lt_trichotomy i j with h|h|h
  · rw [amplitude_before (not_lt.mp g) h]
    have e := pair_bound m h
    rw [top] at e
    linarith
  · subst i; rw [amplitude_top (not_lt.mp g),top]
  rw [amplitude_after h]
  have e := pair_bound m h
  rw [top] at e
  exact nonpos_of_mul_nonpos_right (by linarith : weight S j * ‖block S i x‖ ≤ 0) (wp S j)

theorem peak_endpoint (m : f ∈ extremes S.cover) (l : S.start ≤ j)
    (p : 0 < a) (q : 0 < b) (s : a+b = 1) (u : ‖x‖ ≤ 1) (v : ‖y‖ ≤ 1)
    (e : a • x + b • y = peak S j f) : x = peak S j f := by
  have h : 1 + weight S j ≤ a * ‖block S j x‖ + b * ‖block S j y‖ := by
    have r := congrArg (block S j) e
    rw [map_add,map_smul,map_smul,peak_at,amplitude_top l] at r
    have t := norm_add_le (a • block S j x) (b • block S j y)
    rw [r,norm_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos p,abs_of_pos q,abs_of_pos (add_pos zero_lt_one (wp S j)),component_one m,mul_one] at t
    exact t
  have ex : ‖block S j x‖ = 1 + weight S j := le_antisymm (unit_bound u _) (by
    by_contra! d
    nlinarith [mul_lt_mul_of_pos_left d p,mul_le_mul_of_nonneg_left (unit_bound v j) q.le,
      congrArg (fun t => t * (1 + weight S j)) s])
  have ey : ‖block S j y‖ = 1 + weight S j := le_antisymm (unit_bound v _) (by
    by_contra! d
    nlinarith [mul_lt_mul_of_pos_left d q,mul_le_mul_of_nonneg_left (unit_bound u j) p.le,
      congrArg (fun t => t * (1 + weight S j)) s])
  apply block_ext
  intro i
  rw [peak_at]
  have t := congrArg (block S i) e
  rw [map_add,map_smul,map_smul,peak_at] at t
  have c (z : X S) : part S i (block S i z) = block S i z := by
    change part S i (part S i (view S z)) = _
    rw [part_part,ite_eq_left rfl]; rfl
  have d := component_endpoint (i := i) m p q s (peaked u ex i) (peaked v ey i)
    (amp_nonneg S j i) (by rwa [c,c])
  rwa [c] at d

theorem peak_extreme (m : f ∈ extremes S.cover) (l : S.start ≤ j) :
    peak S j f ∈ atoms (X S) := by
  have u : ‖f‖ ≤ 1 := by simpa [Metric.mem_closedBall] using m.1
  refine mem_extremePoints.mpr ⟨by
    rw [Metric.mem_closedBall,dist_zero_right]; exact (peak_bound _ _).trans u,?_⟩
  rintro x h y d ⟨a,b,p,q,s,e⟩
  rw [Metric.mem_closedBall,dist_zero_right] at h d
  exact ⟨peak_endpoint m l p q s h d e,peak_endpoint m l q p ((add_comm _ _).trans s) d h
    ((add_comm _ _).trans e)⟩

end
end InfiniteFamilies.Coordinate.OrderedPairs
