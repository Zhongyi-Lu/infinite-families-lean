import InfiniteFamilies.PairTail

/-! Finite linear inequality descriptions on every finite-dimensional subspace. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def FiniteTests (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  ∃ T : Set (V →ₗ[ℝ] ℝ), T.Finite ∧ ∀ x : V, ‖x‖ ≤ 1 ↔ ∀ f ∈ T, f x ≤ 1

def test (L : Submodule ℝ (X S)) (i j : ℕ) (f g : Y S →L[ℝ] ℝ) : L →ₗ[ℝ] ℝ :=
  (1 + weight S i)⁻¹ •
    ((f.toLinearMap.comp (block S i) + weight S i • g.toLinearMap.comp (block S j)).comp
      L.subtype)

theorem test_iff (L : Submodule ℝ (X S)) (i j : ℕ) (f g : Y S →L[ℝ] ℝ) (x : L) :
    test L i j f g x ≤ 1 ↔
      f (block S i x.val) + weight S i * g (block S j x.val) ≤ 1 + weight S i := by
  change (1 + weight S i)⁻¹ * (f (block S i x.val) + weight S i * g (block S j x.val)) ≤ 1 ↔ _
  rw [inv_mul_le_iff₀ (add_pos zero_lt_one (wp S i)),mul_one]

theorem section_tests (L : Submodule ℝ (X S)) [FiniteDimensional ℝ L] :
    FiniteTests L := by
  obtain ⟨M,h⟩ := finite_pairs L
  choose T d b m using block_normers S
  let A := ⋃ j ∈ Set.Iio M, ⋃ i ∈ Set.Iio j, ⋃ f ∈ T i, test L i j f '' T j
  have fin : A.Finite := (Set.finite_Iio M).biUnion fun j _ =>
    (Set.finite_Iio j).biUnion fun i _ => (d i).biUnion fun f _ => (d j).image _
  refine ⟨A,fin,fun x => ?_⟩
  change ‖x.val‖ ≤ 1 ↔ _
  rw [h _ x.property]
  constructor
  · intro p a u
    obtain ⟨j,l,v⟩ := Set.mem_iUnion₂.mp u
    obtain ⟨i,r,w⟩ := Set.mem_iUnion₂.mp v
    obtain ⟨f,c,g,e,rfl⟩ := Set.mem_iUnion₂.mp w
    rw [test_iff]
    exact le_trans (add_le_add (upper_eval (b i _ c) _)
      (mul_le_mul_of_nonneg_left (upper_eval (b j _ e) _) (wp S i).le)) (p _ _ r l)
  intro p i j u l
  obtain ⟨f,c,e⟩ := m i x.val
  obtain ⟨g,v,s⟩ := m j x.val
  have z : test L i j f g ∈ A :=
    Set.mem_iUnion₂.mpr ⟨j,l,Set.mem_iUnion₂.mpr ⟨i,u,Set.mem_iUnion₂.mpr ⟨f,c,g,v,rfl⟩⟩⟩
  simpa only [e,s] using (test_iff _ _ _ _ _ x).mp (p _ z)

end
end InfiniteFamilies.Coordinate.OrderedPairs
