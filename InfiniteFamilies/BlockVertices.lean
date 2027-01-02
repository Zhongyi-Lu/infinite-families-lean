import InfiniteFamilies.VertexShare

/-! Extreme points and finite block replacements. -/
namespace InfiniteFamilies.Coordinate.Boundary
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {F : Set (Finset ℕ)} {hf : FullCover F} {s t : Finset ℕ} {i j n : ℕ}

open BlockMeasure
variable {P : Partition} {q k : ℕ} {u r : ℕ → ℕ}

theorem replace_block (p : Independent F P) (f : Dual.Star hf) (m : ‖f‖ ≤ 1)
    {a : ℕ → ℝ} (h : LocalBall F (P.D j) a) :
    ∃ g : Dual.Star hf, ‖g‖ ≤ 1 ∧ ∀ i, cf g i = if i ∈ P.D j then a i else cf f i := by
  let b (l : ℕ) := if l = j then a else cf f
  have l (l : ℕ) : LocalBall F (P.D l) (b l) := by
    by_cases e : l = j
    · simpa [b,e] using h
    simpa [b,e] using local_test f m (P.D l)
  obtain ⟨g,t,w⟩ := p.assemble hf b l
  refine ⟨g,t,fun i => ?_⟩
  rw [w _ i (in_slot P i)]
  by_cases e : i ∈ P.D j
  · simp [b,e,slot_eq e]
  simp [b,e,mt (mem_slot P i j).mp e]

theorem finite_split {a : ℕ → ℝ} (h : LocalBall F s a) (b : s.card ≤ n) :
    SplitAt F s a (share n) := by
  apply h.extract_card b (share_pos n).le (by linarith [share_le n])
  unfold share
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

theorem extreme_vertex (p : Independent F P) {f : Dual.Star hf}
    (e : f ∈ (Metric.closedBall (0 : Dual.Star hf) 1).extremePoints ℝ) (j : ℕ) :
    ∃ v, Vertex F (P.D j) v ∧ ∀ i ∈ P.D j, cf f i = v i := by
  have m : ‖f‖ ≤ 1 := by simpa [Metric.mem_closedBall] using e.1
  obtain ⟨v,w,c,d,h⟩ := finite_split (local_test f m (P.D j)) le_rfl
  obtain ⟨g,b,l⟩ := replace_block p f m c.local_ball
  obtain ⟨z,r,t⟩ := replace_block p f m d
  let a := share (P.D j).card
  have eq : a • g + (1-a) • z = f := by
    apply cf_ext
    intro i
    change a * cf g i + (1-a) * cf z i = cf f i
    rw [l,t]
    by_cases u : i ∈ P.D j
    · simpa [u] using (h i u).symm
    simp only [u,↓reduceIte]
    ring
  have seg : f ∈ openSegment ℝ g z :=
    ⟨a,1-a,share_pos _,by unfold a; linarith [share_le (P.D j).card],by ring,eq⟩
  have q := ((mem_extremePoints.mp e).2 g (by simpa [Metric.mem_closedBall] using b)
    z (by simpa [Metric.mem_closedBall] using r) seg).1
  refine ⟨v,c,fun i hi => ?_⟩
  rw [← q,l,ite_eq_left hi]

theorem extreme_signed (p : Independent F P) {f : Dual.Star hf}
    (e : f ∈ (Metric.closedBall (0 : Dual.Star hf) 1).extremePoints ℝ) : f ∈ W hf := by
  have a : Face F {i | cf f i ≠ 0} := by
    intro t ht
    apply p t
    intro j
    obtain ⟨v,⟨s,_,hs,_,b⟩,h⟩ := extreme_vertex p e j
    apply hf.2 _ hs
    intro i hi
    obtain ⟨m,u⟩ := mem_inter.mp hi
    by_contra z
    have a : |cf f i| = 0 := by rw [h i m,b i,ite_eq_right z]
    exact ht u (abs_eq_zero.mp a)
  refine ⟨_,(face_iff hf _).mp a,fun i => ?_⟩
  rw [bits_indicator]
  refine ⟨fun u => ?_,not_not.mp⟩
  obtain ⟨j,m⟩ := P.covers i
  obtain ⟨v,⟨s,_,_,_,b⟩,h⟩ := extreme_vertex p e j
  have l : |cf f i| = _ := (congrArg abs (h i m)).trans (b i)
  by_cases z : i ∈ s
  · simpa [z] using l
  exact False.elim (u (abs_eq_zero.mp (by simpa [z] using l)))

end
end InfiniteFamilies.Coordinate.Boundary
