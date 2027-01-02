import InfiniteFamilies.PairStep

/-! A pointwise criterion for a positive Aron–Lohman coefficient. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

theorem old_tight {x : X S} (b : ‖view S x‖ ≤ 1) (v : tight x i j) :
    ‖block S i x‖ = 1 ∧ ‖block S j x‖ = 1 := by
  have d (k) : ‖block S k x‖ ≤ 1 := (part_le k (view S x)).trans b
  unfold tight at v
  constructor
  · linarith [d i,mul_le_of_le_one_right (wp S i).le (d j)]
  · apply le_antisymm (d j)
    by_contra! w
    linarith [d i,mul_lt_of_lt_one_right (wp S i) w]

theorem common_first {x : X S} (b : ‖view S x‖ ≤ 1) (a : ¬ Triple x) :
    ∃ k, S.start ≤ k ∧ ∀ i j, i < j → tight x i j → i = k := by
  by_cases p : ∃ k n, k < n ∧ tight x k n
  · obtain ⟨k,n,l,d⟩ := p
    obtain ⟨u,v⟩ := old_tight b d
    refine ⟨k,?_,?_⟩
    · by_contra! h
      simp [before x h] at u
    intro i j h w
    obtain ⟨g,f⟩ := old_tight b w
    rcases lt_trichotomy i k with r|r|r
    · exact (a ⟨i,k,n,r,l,g,u,v⟩).elim
    · exact r
    exact (a ⟨k,i,j,r,h,u,g,f⟩).elim
  exact ⟨S.start,le_rfl,fun i j l d => (p ⟨i,j,l,d⟩).elim⟩

theorem extend_tight {x : X S} (b : ‖view S x‖ ≤ 1) (l : S.start ≤ i)
    (u : i < j) (d : tight x i j) (t : ℝ) (p : 0 ≤ t) (q : t ≤ 1) :
    validPair (prolong x (peak S i (view S x)) t) i j := by
  obtain ⟨v,w⟩ := old_tight b d
  have f : block S i (prolong x (peak S i (view S x)) t) =
      (1-t*weight S i) • block S i x := by
    unfold prolong
    rw [map_add,map_smul,map_sub,peak_at,amplitude_top l]
    change block S i x + t • (block S i x - (1+weight S i) • block S i x) = _
    module
  have g : block S j (prolong x (peak S i (view S x)) t) = (1+t) • block S j x := by
    unfold prolong
    rw [map_add,map_smul,map_sub,peak_at,amplitude_after u,zero_smul,sub_zero,add_smul,one_smul]
  have r := sub_nonneg.mpr ((mul_le_of_le_one_left (wp S i).le q).trans (wo S i).le)
  unfold validPair
  rw [f,g,norm_smul,norm_smul,v,w,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg r,abs_of_nonneg (add_nonneg zero_le_one p)]
  exact le_of_eq (by ring)

theorem hasWeight_iff {x : X S} (m : ‖x‖ ≤ 1) : HasWeight x ↔ ¬ Triple x := by
  refine ⟨excludes_triple,fun a => ?_⟩
  by_cases b : ∀ i, ‖block S i x‖ ≤ 1
  · have v : ‖view S x‖ ≤ 1 := of_parts zero_le_one b
    obtain ⟨k,l,h⟩ := common_first v a
    obtain ⟨t,p,r⟩ := inward (z := peak S k (view S x)) m (by
      intro i j u d
      have q := h i j u d
      subst i
      exact extend_tight v l u d)
    exact positive_step (weight_hull (peak_inside v l)) p r
  push Not at b
  obtain ⟨i,d⟩ := b
  exact weight_outside m d

end
end InfiniteFamilies.Coordinate.OrderedPairs
