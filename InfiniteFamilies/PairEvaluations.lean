import InfiniteFamilies.PairUpperLimit

/-! Only finitely many values of the ordered norming family occur at each extreme point. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

def functional (S : Model) (i j : ℕ) (f g : Y S →L[ℝ] ℝ) : X S →ₗ[ℝ] ℝ :=
  (1 + weight S i)⁻¹ •
    (f.toLinearMap.comp (block S i) + weight S i • g.toLinearMap.comp (block S j))

def testing (S : Model) (T : ℕ → Set (Y S →L[ℝ] ℝ)) :=
  {L : X S →ₗ[ℝ] ℝ | ∃ i j, i < j ∧ ∃ f ∈ T i, ∃ g ∈ T j, L = functional S i j f g}

theorem functional_eq (x : X S) (i j : ℕ) (f g : Y S →L[ℝ] ℝ) :
    functional S i j f g x =
      (1+weight S i)⁻¹ * (f (block S i x) + weight S i * g (block S j x)) := rfl

theorem finite_at_peak {T : ℕ → Set (Y S →L[ℝ] ℝ)} (d : ∀ i, (T i).Finite)
    {e : X S} (m : e ∈ atoms (X S)) :
    ((fun L : X S →ₗ[ℝ] ℝ => L e) '' testing S T).Finite := by
  obtain ⟨n,_,f,_,rfl⟩ := atom_iff.mp m
  let e := peak S n f
  let A := insert (0:ℝ) (⋃ l ∈ Set.Iic n, (fun g : Y S →L[ℝ] ℝ => g (block S l e)) '' T l)
  have a : A.Finite := ((Set.finite_Iic n).biUnion (fun l _ => (d l).image _)).insert _
  have b (l) (g) (h : g ∈ T l) : g (block S l e) ∈ A := by
    rcases le_or_gt l n with u|u
    · exact Set.mem_insert_of_mem _ (Set.mem_iUnion₂.mpr ⟨l,u,g,h,rfl⟩)
    simp [A,e,peak_at,amplitude_after u]
  let c (l) (z : ℝ × ℝ) := (1+weight S l)⁻¹ * (z.1 + weight S l * z.2)
  have H : (insert (0:ℝ) (⋃ l ∈ Set.Iic n, c l '' (A ×ˢ A))).Finite :=
    ((Set.finite_Iic n).biUnion fun l _ => (a.prod a).image _).insert _
  refine H.subset ?_
  rintro _ ⟨_,⟨i,j,u,g,h,w,p,rfl⟩,rfl⟩
  rcases le_or_gt i n with r|r
  · exact Set.mem_insert_of_mem _ (Set.mem_iUnion₂.mpr
      ⟨i,r,(g (block S i e),w (block S j e)),⟨b i g h,b j w p⟩,rfl⟩)
  exact Or.inl (by simp [functional_eq,peak_at,amplitude_after r,amplitude_after (r.trans u)])

theorem finite_evaluations (S : Model) : FiniteEvaluations (X S) := by
  choose T d b m using block_normers S
  refine ⟨testing S T,?_,fun _ h => finite_at_peak d h⟩
  intro x r
  rw [norm_pair]
  constructor
  · rintro h _ ⟨i,j,u,f,c,g,e,rfl⟩
    rw [functional_eq,inv_mul_le_iff₀ (add_pos zero_lt_one (wp S i)),mul_comm _ r]
    exact (add_le_add (upper_eval (b i _ c) _) (mul_le_mul_of_nonneg_left
      (upper_eval (b j _ e) _) (wp S i).le)).trans (h i j u)
  intro h i j u
  obtain ⟨f,c,e⟩ := m i x
  obtain ⟨g,v,s⟩ := m j x
  have w := h _ ⟨i,j,u,f,c,g,v,rfl⟩
  rwa [functional_eq,e,s,inv_mul_le_iff₀ (add_pos zero_lt_one (wp S i)),mul_comm _ r] at w

theorem Track.continuous_iff (D : Track S) (p : 0 ≤ t) (q : t ≤ 1) :
    ContinuousWithinAt coefficient (Metric.closedBall (0:X S) 1) (D.point t) ↔ 1/3 ≤ t := by
  rw [radial_criterion (finite_evaluations S) (D.unit p q),D.exact_point p q]
  constructor
  · intro h
    have e := tendsto_nhds_unique (D.radial p q) h
    linarith [show (1-t)/2 ≤ t from (le_max_right _ _).trans e.le]
  intro u
  have h := D.radial p q
  rwa [max_eq_left (by linarith : (1-t)/2 ≤ t)] at h

end
end InfiniteFamilies.Coordinate.OrderedPairs
