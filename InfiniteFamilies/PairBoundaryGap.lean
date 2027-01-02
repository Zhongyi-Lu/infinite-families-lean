import InfiniteFamilies.PairGap

/-! The same norming set works at every unit vector. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def Norms (T : Set (V →ₗ[ℝ] ℝ)) := ∀ x r, ‖x‖ ≤ r ↔ ∀ f ∈ T, f x ≤ r

theorem gap_norms (S : Model) : ∃ T : Set (X S →ₗ[ℝ] ℝ),
    Norms T ∧ ∀ x : X S, ‖x‖ ≤ 1 → GapAt T x := by
  choose T d b m using block_normers S
  refine ⟨testing S T,?_,?_⟩
  · intro x r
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
  intro x h
  obtain ⟨N,w⟩ := eventually_atTop.1 ((vanishes x).norm.eventually
    (gt_mem_nhds (show ‖(0:Y S)‖ < 1/2 by norm_num)))
  have A := (eventually_all_finite (Set.finite_Iio N)).mpr (fun i _ =>
    (eventually_all_finite (d i)).mpr (fun f l => row_gap h i f (b i f l) T d b))
  obtain ⟨r,E,l,F⟩ := (A.and (Track.left_range.and
    (eventually_nhdsWithin_of_eventually_nhds (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1))))).exists
  refine ⟨r,l.2,?_⟩
  rintro _ ⟨i,j,u,f,c,g,e,rfl⟩ v
  rcases lt_or_ge i N with p|p
  · exact E i p f c j u g e v
  have R : (1:ℝ)/2 ≤ r := F
  have y : f (block S i x) ≤ 1/2 := (upper_eval (b i f c) _).trans (w i p).le
  have z : g (block S j x) ≤ 1/2 := (upper_eval (b j g e) _).trans (w j (p.trans u.le)).le
  apply le_trans _ R
  rw [functional_eq,inv_mul_le_iff₀ (add_pos zero_lt_one (wp S i))]
  linarith [mul_le_mul_of_nonneg_left z (wp S i).le]

end
end InfiniteFamilies.Coordinate.OrderedPairs
