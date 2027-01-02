import InfiniteFamilies.ExtractVertex

/-! Choosing a signed maximal face in each block gives a genuine extreme
point of the full dual ball. Coordinate equality determines the functional. -/
namespace InfiniteFamilies.Coordinate.Boundary
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {F : Set (Finset ℕ)} {hf : FullCover F} {s t : Finset ℕ} {i j n : ℕ}

open BlockMeasure
variable {P : Partition} {f g y : Dual.Star hf}

theorem cf_ext (h : ∀ i, cf f i = cf g i) : f = g := by
  apply ContinuousLinearMap.ext
  intro x
  apply tendsto_nhds_unique (f.continuous.continuousAt.tendsto.comp x.tendsto_trunc)
  have l := g.continuous.continuousAt.tendsto.comp x.tendsto_trunc
  apply l.congr
  intro s
  change g (x.trunc s) = f (x.trunc s)
  rw [trunc_val,trunc_val]
  exact sum_congr rfl fun i _ => by rw [h i]

theorem fixed_at {a b r x z : ℝ} (p : 0 < a) (q : 0 < b) (u : a+b=1)
    (e : a*x+b*z=r) (l : |x| ≤ 1) (m : |z| ≤ 1) (n : |r| = 1) : x = r := by
  obtain ⟨lx,hx⟩ := abs_le.mp l
  obtain ⟨lz,hz⟩ := abs_le.mp m
  rcases le_total 0 r with t|t
  · rw [abs_of_nonneg t] at n
    apply le_antisymm (hx.trans_eq n.symm)
    by_contra! h
    linarith [mul_lt_mul_of_pos_left (h.trans_eq n) p,mul_le_mul_of_nonneg_left hz q.le]
  rw [abs_of_nonpos t] at n
  apply le_antisymm _ (by linarith)
  by_contra! h
  linarith [mul_lt_mul_of_pos_left (show -1 < x by linarith) p,
    mul_le_mul_of_nonneg_left lz q.le]

theorem forced_zero (m : ‖g‖ ≤ 1) (a : ∀ j ∈ t, |cf g j| = 1)
    (d : i ∉ t) (b : insert i t ∉ F) : cf g i = 0 := by
  have l : ∀ u ⊆ insert i t, u ∈ F → u.card ≤ t.card := by
    intro u sub h
    have z := card_lt_card (show u ⊂ insert i t from ⟨sub,
      fun e => b ((Subset.antisymm e sub).symm ▸ h)⟩)
    rwa [card_insert_of_notMem d,Nat.lt_succ_iff] at z
  have c := card_bound g m _ _ l
  have eq : ∑ j ∈ t, |cf g j| = ∑ _j ∈ t, (1:ℝ) := sum_congr rfl a
  rw [sum_insert d,eq,sum_const,nsmul_eq_mul,mul_one] at c
  exact abs_eq_zero.mp (by linarith [abs_nonneg (cf g i)])

theorem endpoint (v : ∀ j, ∃ e, Vertex F (P.D j) e ∧ ∀ i ∈ P.D j, cf f i = e i)
    (m : ‖g‖ ≤ 1) (n : ‖y‖ ≤ 1) {a b : ℝ} (p : 0 < a) (q : 0 < b)
    (u : a+b=1) (eq : a • g + b • y = f) : g = f := by
  have fix (i) (t : |cf f i| = 1) : cf g i = cf f i :=
    fixed_at p q u (congrArg (fun z => cf z i) eq)
      ((cf_le _ _).trans m) ((cf_le _ _).trans n) t
  apply cf_ext
  intro i
  obtain ⟨j,h⟩ := P.covers i
  obtain ⟨e,⟨t,d,r,w,z⟩,l⟩ := v j
  by_cases b : i ∈ t
  · exact fix i (by rw [l i h,z]; simp [b])
  have a (k) (m : k ∈ t) : |cf g k| = 1 := by
    have t : |cf f k| = 1 := by rw [l k (d m),z]; simp [m]
    rwa [fix k t]
  have bad : insert i t ∉ F := fun u => b (by
    have eq := w _ (insert_subset h d) u (subset_insert _ _)
    exact eq ▸ mem_insert_self i t)
  rw [forced_zero m a b bad,l i h]
  exact (abs_eq_zero.mp (by simpa [b] using z i)).symm

theorem extreme (m : ‖f‖ ≤ 1)
    (v : ∀ j, ∃ e, Vertex F (P.D j) e ∧ ∀ i ∈ P.D j, cf f i = e i) :
    f ∈ (Metric.closedBall (0 : Dual.Star hf) 1).extremePoints ℝ := by
  refine mem_extremePoints.mpr ⟨by simpa [Metric.mem_closedBall] using m,?_⟩
  rintro g hg y hy ⟨a,b,p,q,u,eq⟩
  rw [Metric.mem_closedBall,dist_zero_right] at hg hy
  exact ⟨endpoint v hg hy p q u eq,endpoint v hy hg q p
    ((add_comm _ _).trans u) ((add_comm _ _).trans eq)⟩

end
end InfiniteFamilies.Coordinate.Boundary
