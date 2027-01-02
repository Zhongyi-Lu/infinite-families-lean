import InfiniteFamilies.FiniteVertices

/-! A finite local dual ball is exactly the convex hull of its signed maximal faces,
where values outside the restriction are ignored. -/
namespace InfiniteFamilies.Coordinate.Boundary
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {F : Set (Finset ℕ)} {hf : FullCover F} {s t : Finset ℕ} {i j n : ℕ}

variable {a b : ℕ → ℝ}

def cut (s : Finset ℕ) (a : ℕ → ℝ) (i) := if i ∈ s then a i else 0

theorem eval_cut (L : (ℕ → ℝ) →L[ℝ] ℝ) (s : Finset ℕ) (a : ℕ → ℝ) :
    L (cut s a) = ∑ i ∈ s, L (Pi.single i 1) * a i := by
  have e : cut s a = ∑ i ∈ s, a i • (Pi.single i 1 : ℕ → ℝ) := by
    funext j
    simp [cut,Pi.single_apply]
  rw [e,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

theorem LocalBall.hull (h : LocalBall F s a) :
    cut s a ∈ convexHull ℝ (↑(vertices F s) : Set (ℕ → ℝ)) := by
  by_contra z
  have cl := ((vertices F s).finite_toSet.isCompact_convexHull ℝ).isClosed
  obtain ⟨L,c,lt,gt⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) cl z
  obtain ⟨v,m,l⟩ := h.dominated fun i => L (Pi.single i 1)
  have eq : cut s v = v := by
    funext i
    by_cases hi : i ∈ s
    · simp [cut,hi]
    simp [cut,hi,(mem_vertices.mp m).outside hi]
  have e := lt v (subset_convexHull ℝ _ m)
  rw [← eq,eval_cut] at e
  rw [eval_cut] at gt
  exact (not_lt_of_ge l) (e.trans gt)

theorem LocalBall.congr (h : LocalBall F s a) (g : ∀ i ∈ s, a i = b i) : LocalBall F s b := by
  intro x
  obtain ⟨v,d,c,l⟩ := h x
  exact ⟨v,d,c,le_trans (le_of_eq (sum_congr rfl fun i hi => by rw [g i hi])) l⟩

theorem local_convex (F : Set (Finset ℕ)) (s) : Convex ℝ {a | LocalBall F s a} := by
  intro a ha b hb c d u v e x
  obtain ⟨t,p,m,g⟩ := ha x
  obtain ⟨r,q,n,k⟩ := hb x
  have nn (i : ℕ) :
      |x i| * |(c • a + d • b) i| ≤ c * (|x i| * |a i|) + d * (|x i| * |b i|) := by
    change |x i| * |c*a i + d*b i| ≤ _
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)).trans_eq ?_
    rw [abs_mul,abs_mul,abs_of_nonneg u,abs_of_nonneg v]
    ring
  have z := sum_le_sum (s := s) fun i _ => nn i
  rw [sum_add_distrib,← mul_sum,← mul_sum] at z
  have y := z.trans (add_le_add (mul_le_mul_of_nonneg_left g u)
    (mul_le_mul_of_nonneg_left k v))
  rcases le_total (mass t x) (mass r x) with h|h
  · refine ⟨r,q,n,y.trans ?_⟩
    conv_rhs => rw [← one_mul (mass r x),← e,add_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_left h u) _
  refine ⟨t,p,m,y.trans ?_⟩
  conv_rhs => rw [← one_mul (mass t x),← e,add_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left h v) _

theorem local_iff_hull :
    LocalBall F s a ↔ cut s a ∈ convexHull ℝ (↑(vertices F s) : Set (ℕ → ℝ)) := by
  refine ⟨LocalBall.hull,fun h => ?_⟩
  have z : LocalBall F s (cut s a) :=
    convexHull_min (fun _ m => (mem_vertices.mp m).local_ball) (local_convex _ _) h
  exact z.congr fun i hi => by simp [cut,hi]

end
end InfiniteFamilies.Coordinate.Boundary
