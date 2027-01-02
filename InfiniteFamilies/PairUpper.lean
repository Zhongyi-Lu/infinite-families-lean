import InfiniteFamilies.PairRead

/-! Arbitrarily late bad blocks prevent an increase of the optimal radius. The same radius is witnessed on a complemented isometric copy. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

theorem rows_upper (d : Radius S.cover α) (l : r ≤ 1)
    (b : Metric.closedBall (0 : SequenceHull.Rows (X S)) r ⊆ body (SequenceHull.Rows (X S))) :
    r ≤ α := by
  by_cases u : r < 0
  · exact u.le.trans d.nonneg
  apply d.largest
  intro f m
  rw [hull_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε p
  by_contra! c
  have bad (n) : ∃ y : Y S, ‖y‖ ≤ r ∧ ∀ g ∈ stage S.cover n, ε ≤ ‖y-g‖ := by
    refine ⟨r • f,?_,fun g v => ?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (not_lt.mp u)]
      exact mul_le_of_le_one_right (not_lt.mp u) m
    rw [← dist_eq_norm]
    exact c g (Set.mem_iUnion.mpr ⟨n,v⟩)
  have e := half_pos (half_pos p)
  obtain ⟨n,h⟩ := (sequence_criterion _ _).mp b _ e
  obtain ⟨k,a⟩ := scalar_depth e
  obtain ⟨i,q,y,w,t⟩ := single_failure S.independent p bad l (k+n) S.start
  obtain ⟨x,v,z⟩ := h (peak S i y) ((peak_bound _ _).trans w)
  obtain ⟨g,u',d'⟩ := read_average i v a
  have j := (read_le (peak S i y - x) i).trans_lt z
  rw [map_sub,read_peak q.le] at j
  have g' := t g u' (part S i (y-g)) (by rw [one_smul]; exact part_agree _ _)
  rw [map_sub] at g'
  linarith [norm_sub_le_norm_sub_add_norm_sub (part S i y) (readAt S i x) (part S i g)]

theorem factor_nontrivial (S : Model) : Nontrivial (X S) := by
  obtain ⟨x,h,_⟩ := isolated_block S (le_refl S.start)
  exact ⟨x,0,fun e => by norm_num [e] at h⟩

theorem ordered_profile (d : Radius S.cover α) : Profile (X S) α := by
  let _ := factor_nontrivial S
  obtain ⟨f,m⟩ := has_extreme S
  have e : (atoms (X S)).Nonempty := ⟨_,peak_extreme m (le_refl S.start)⟩
  obtain ⟨r,_,l,h,v⟩ := worst_directions _ e
  have a := (h α).mp (rows_lower d)
  have b := rows_upper d l ((h r).mpr le_rfl)
  have z := le_antisymm a b
  subst r
  exact ⟨generated S,h,v⟩

end
end InfiniteFamilies.Coordinate.OrderedPairs
