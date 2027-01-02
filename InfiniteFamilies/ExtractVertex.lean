import InfiniteFamilies.FiniteMixture

/-! Peel a vertex off a finite convex combination. A common lower bound on
the coefficient is available on all blocks of bounded size. -/
namespace InfiniteFamilies.Coordinate.Boundary
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {F : Set (Finset ℕ)} {hf : FullCover F} {s t : Finset ℕ} {i j n : ℕ}

variable {a : ℕ → ℝ} {δ : ℝ}

def SplitAt (F : Set (Finset ℕ)) (s : Finset ℕ) (a : ℕ → ℝ) (δ : ℝ) :=
  ∃ e b, Vertex F s e ∧ LocalBall F s b ∧ ∀ i ∈ s, a i = δ * e i + (1-δ) * b i

theorem LocalBall.extract (h : LocalBall F s a) (u : δ < 1)
    (low : (vertices F s).card • δ ≤ 1) : SplitAt F s a δ := by
  obtain ⟨w,p,b,e⟩ := Finset.mem_convexHull'.mp h.hull
  let V := vertices F s
  have non : V.Nonempty := by
    by_contra! z
    change ∑ i ∈ V, w i = 1 at b
    simp [z] at b
  obtain ⟨v,m,g⟩ := exists_max_image V w non
  have t : δ ≤ w v := by
    by_contra! z
    have y : ∑ i ∈ V, w i < ∑ _i ∈ V, δ :=
      sum_lt_sum_of_nonempty non fun i hi => (g i hi).trans_lt z
    rw [sum_const] at y
    exact (y.trans_le low).ne b
  let c := fun i => w i - if i = v then δ else 0
  have r (i) (hi : i ∈ V) : 0 ≤ c i := by
    unfold c
    split
    · next l => exact sub_nonneg.mpr (l.symm ▸ t)
    rw [sub_zero]
    exact p i hi
  have z : ∑ i ∈ V, c i = 1-δ := by
    unfold c
    have j : ∑ i ∈ V, w i = 1 := b
    rw [sum_sub_distrib,j]
    simp [m]
  let y := ∑ i ∈ V, (c i / (1-δ)) • i
  have q : 0 < 1-δ := sub_pos.mpr u
  have a' : LocalBall F s y := by
    apply (local_convex F s).sum_mem (t := V) (w := fun i => c i / (1-δ))
      (z := fun i => i)
    · exact fun i hi => div_nonneg (r i hi) q.le
    · rw [← sum_div,z,div_self q.ne']
    exact fun i hi => (mem_vertices.mp hi).local_ball
  refine ⟨v,y,mem_vertices.mp m,a',?_⟩
  have f : δ • v + (1-δ) • y = cut s a := by
    unfold y
    rw [Finset.smul_sum]
    have t : ∑ i ∈ V, (1-δ) • (c i / (1-δ)) • i = ∑ i ∈ V, c i • i := by
      exact sum_congr rfl fun i _ => by rw [smul_smul,mul_div_cancel₀ _ q.ne']
    rw [t]
    have l : ∑ i ∈ V, c i • i = (∑ i ∈ V, w i • i) - δ • v := by
      unfold c
      simp only [sub_smul,ite_smul,zero_smul,sum_sub_distrib]
      simp [m]
    rw [l,add_sub_cancel,e]
  intro i hi
  have l := congrFun f.symm i
  simpa [cut,hi] using l

theorem LocalBall.extract_card (h : LocalBall F s a) (b : s.card ≤ n)
    (p : 0 ≤ δ) (u : δ < 1) (l : (3:ℝ)^n * δ ≤ 1) : SplitAt F s a δ := by
  apply h.extract u
  rw [nsmul_eq_mul]
  have y : (vertices F s).card ≤ 3^n :=
    (vertices_card F s).trans (Nat.pow_le_pow_right (by decide) b)
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast y) p).trans l

end
end InfiniteFamilies.Coordinate.Boundary
