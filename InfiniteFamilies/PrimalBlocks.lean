import InfiniteFamilies.PrimalChoice

/-! Successive norm witnesses and small mass away from one active block. -/
namespace InfiniteFamilies.Coordinate.LocalPrimal
open Finset Filter Topology
open scoped Classical ZeroAtInfty lp
noncomputable section
variable {F : Set (Finset ℕ)} {hf : FullCover F} {Y : Submodule ℝ (Dual.X hf)}
  {J : Set (Finset ℕ)} {i j n : ℕ} {s : Finset ℕ} {b ε : ℝ}

def err (n : ℕ) : ℝ := (1 / (Crossing.mesh n : ℝ)) / 8

theorem err_pos (n) : 0 < err n := by unfold err Crossing.mesh; positivity

theorem err_sum (d : Finset ℕ) : ∑ i ∈ d, err i ≤ 1/8 := by
  unfold err
  rw [← sum_div]
  exact div_le_div_of_nonneg_right (Crossing.mesh_sum d) (by norm_num)

def Block (J : Set (Finset ℕ)) (x : Dual.X hf) (t : Finset ℕ) (i n m : ℕ) :=
  ‖x‖ = 1 ∧ Late x n ∧ t ∈ F ∧ 3/4 < mass t x.val ∧
    (∀ j ∈ t, n ≤ j ∧ j < m) ∧
    (∀ s ∈ J, (∃ j ∈ s, j < n) → mass s x.val ≤ err i) ∧
    (∀ s ∈ F, (∀ j ∈ s, m ≤ j) → mass s x.val ≤ err i)

theorem next (a : Available Y J) (i n : ℕ) :
    ∃ (x : Y) (t : Finset ℕ) (m : ℕ), n < m ∧ Block J x.val t i n m := by
  obtain ⟨x,u,l,h⟩ := a n _ (err_pos i)
  have e : ¬ Below F x.val.val (3/4) := by
    rw [← Space.norm_le_iff]
    change ¬ ‖x‖ ≤ 3/4
    rw [u]
    norm_num
  unfold Below at e
  push Not at e
  obtain ⟨t,f,g⟩ := e
  obtain ⟨s,d⟩ := x.val.valid.2 _ (err_pos i)
  let m := n + t.sup id + s.sup id + 1
  refine ⟨x,t \ range n,m,by unfold m; omega,u,l,hf.2 _ f _ sdiff_subset,
    ?_,?_,h,?_⟩
  · have z : mass (t ∩ range n) x.val.val = 0 := sum_eq_zero fun j hj =>
      abs_eq_zero.mpr (l j (mem_range.mp (mem_inter.mp hj).2))
    rwa [← mass_split t (range n),z,add_zero] at g
  · intro j hj
    obtain ⟨hj,nj⟩ := mem_sdiff.mp hj
    have a : j ≤ t.sup id := le_sup (f := id) hj
    exact ⟨not_lt.mp (mt mem_range.mpr nj),by unfold m; omega⟩
  intro r hr p
  apply d _ hr
  refine disjoint_left.mpr fun j jr js => ?_
  have b : j ≤ s.sup id := le_sup (f := id) js
  have := p j jr
  unfold m at this
  omega

structure Chain (Y : Submodule ℝ (Dual.X hf)) (J : Set (Finset ℕ)) (N : ℕ) where
  y : ℕ → Y
  t : ℕ → Finset ℕ
  c : ℕ → ℕ
  first : c 0 = N
  inc : StrictMono c
  ok : ∀ i, Block J (y i).val (t i) i (c i) (c (i+1))

def build (a : Available Y J) (N : ℕ) : Chain Y J N := by
  choose x t m h using next a
  let c : ℕ → ℕ := Nat.rec N fun n => m n
  exact ⟨fun i => x i (c i),fun i => t i (c i),c,rfl,
    strictMono_nat_of_lt_succ fun i => (h i (c i)).1,fun i => (h i (c i)).2⟩
end
end InfiniteFamilies.Coordinate.LocalPrimal
