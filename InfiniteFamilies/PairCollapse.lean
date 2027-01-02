import InfiniteFamilies.PairSeries

/-! At every sphere point any convex series of extreme points uses only two finite peak layers. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

theorem sphere_pair {x : X S} (m : ‖x‖ = 1) : ∃ i j, i < j ∧ tight x i j := by
  by_contra! h
  obtain ⟨t,p,r⟩ := inward (z := 0) m.le (fun i j l v => (h i j l v).elim)
  have e : prolong x 0 t = (1+t) • x := by simp [prolong,add_smul]
  rw [e,norm_smul,m,mul_one,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < 1+t)] at r
  linarith

def layer (S : Model) (i : ℕ) := if S.start ≤ i then peak S i '' extremes S.cover else ∅

theorem layer_finite (S : Model) (i : ℕ) : (layer S i).Finite := by
  unfold layer
  split
  · exact peak_finite ‹_›
  · exact Set.finite_empty

theorem layer_atoms (S : Model) (i : ℕ) : layer S i ⊆ atoms (X S) := by
  unfold layer
  split
  · exact fun _ h => atom_iff.mpr ⟨i,‹_›,h⟩
  · exact Set.empty_subset _

theorem series_layers {x : X S} (l : i < j) (h : tight x i j)
    (s : ExtremeSeries x) : x ∈ convexHull ℝ (layer S i ∪ layer S j) := by
  obtain ⟨F,d,q,u⟩ := pair_support l h
  obtain ⟨w,z,p,a,b,t⟩ := s
  apply series_finite p a t ((layer_finite S i).union (layer_finite S j))
  intro n c
  have r : ‖z n‖ ≤ 1 := by simpa [Metric.mem_closedBall] using (b n).1
  have v := u _ r (series_support p a b t d q c)
  obtain ⟨k,o,f,g,e⟩ := atom_iff.mp (b n)
  rw [← e] at v ⊢
  have y : peak S k f ∈ layer S k := by rw [layer,ite_eq_left o]; exact ⟨f,g,rfl⟩
  rcases touches_peak g v with rfl|rfl
  · exact Or.inl y
  · exact Or.inr y

theorem sphere_finite {x : X S} (m : ‖x‖ = 1) (s : ExtremeSeries x) :
    x ∈ convexHull ℝ (atoms (X S)) := by
  obtain ⟨i,j,l,h⟩ := sphere_pair m
  exact convexHull_mono (Set.union_subset (layer_atoms S i) (layer_atoms S j))
    (series_layers l h s)

end
end InfiniteFamilies.Coordinate.OrderedPairs
